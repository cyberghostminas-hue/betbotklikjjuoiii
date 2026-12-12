#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
🏆 MaxStats Casa de Apuestas — Beta 1.0
- Cuotas: Pinnacle (The Odds API) + modelo propio MonteCarlo (Dixon-Coles)
- Datos: Football-Data.org
- Wallet transaccional en Postgres
- Depósitos por captura → grupo admin
- Liquidación automática
- UI en rejilla 2/3 columnas
- /diagodds y /diagmatches para diagnóstico
"""

import os, asyncio, time, json, math, threading, unicodedata, random
from datetime import datetime, date, timedelta
from contextlib import contextmanager
from decimal import Decimal
import numpy as np
import requests
import psycopg2
from psycopg2 import pool
from dotenv import load_dotenv
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import (Application, CommandHandler, CallbackQueryHandler,
                            MessageHandler, ContextTypes, ApplicationHandlerStop, filters)

load_dotenv()

try:
    import google.generativeai as genai
    GENAI_DISPONIBLE = True
except ImportError:
    GENAI_DISPONIBLE = False


# ============================================================================
# CONFIG
# ============================================================================
def _env(key, default=""):
    v = os.getenv(key, default)
    if v is None:
        return default
    return v.strip().replace("\t", "").replace("\r", "").replace("\n", "")


TELEGRAM_TOKEN = _env("TELEGRAM_TOKEN")
FD_KEY = _env("FOOTBALL_DATA_KEY")
ADMIN_ID = int(_env("ADMIN_ID", "0") or "0")
ADMIN_GROUP_ID = int(_env("ADMIN_GROUP_ID", "0") or "0")
DATABASE_URL = _env("DATABASE_URL")
GEMINI_KEY = _env("GEMINI_KEY")
ODDS_API_KEY = _env("ODDS_API_KEY")

TARJETA = _env("TARJETA", "0000 0000 0000 0000")
NUM_VERIFICACION = _env("NUM_VERIFICACION", "00000000")
DEPOSITO_MIN = float(_env("DEPOSITO_MIN", "100"))
DEPOSITO_MAX = float(_env("DEPOSITO_MAX", "100000"))
RETIRO_MIN = float(_env("RETIRO_MIN", "100"))
APUESTA_MIN = float(_env("APUESTA_MIN", "10"))
APUESTA_MAX = float(_env("APUESTA_MAX", "5000"))

_beta_raw = _env("BETA_WHITELIST", "")
BETA_WHITELIST = {int(x) for x in _beta_raw.split(",") if x.strip().isdigit()}
BETA_CERRADA = bool(BETA_WHITELIST)

VERIFICAR_INTERVALO_MIN = 5
TTL_FIXTURES = 1800
TTL_TEAM_MATCHES = 7200
TTL_ESTADO_PARTIDO = 60
TTL_MODELO = 1800

BASE = "https://api.football-data.org/v4"
HEADERS_FD = {"X-Auth-Token": FD_KEY} if FD_KEY else {}

_last_call = 0.0
_pool = None
_llm_model = None

# === MODELO MONTE CARLO ===
RHO_DC = -0.13
N_SIMULACIONES = 20000
CASA_MARGEN = float(_env("CASA_MARGEN", "0.06"))  # 6% margen casa para cuotas propias


# ============================================================================
# LIGAS
# ============================================================================
LIGAS_ODDS = {
    "2014": "soccer_spain_la_liga",
    "2021": "soccer_epl",
    "2019": "soccer_italy_serie_a",
    "2002": "soccer_germany_bundesliga",
    "2015": "soccer_france_ligue_one",
    "2001": "soccer_uefa_champs_league",
    "2146": "soccer_uefa_europa_league",
    "2003": "soccer_netherlands_eredivisie",
    "2017": "soccer_portugal_primeira_liga",
    "2016": "soccer_efl_champ",
    "2013": "soccer_brazil_campeonato",
    "2152": "soccer_usa_mls",
}

ODDS_REGION = "eu"
ODDS_BOOKMAKER = "pinnacle"
ODDS_MERCADOS = "h2h,totals"
ODDS_MERCADOS_FALLBACK = "h2h"
TTL_CUOTAS = 1800


# ============================================================================
# UTILIDADES
# ============================================================================
def log(msg):
    print(f"[{datetime.now().strftime('%H:%M:%S')}] {msg}")


def esc(t):
    if t is None:
        return ""
    return str(t).replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def code(t):
    return f"<code>{t}</code>"


def poisson_pmf(k, lam):
    if lam <= 0:
        return 1.0 if k == 0 else 0.0
    return math.exp(-lam) * (lam ** k) / math.factorial(k)


def prob_a_cuota(p, margen=CASA_MARGEN):
    """Convierte probabilidad (0-100) a cuota con margen de casa."""
    if p is None or p <= 0.1:
        return 50.00
    if p >= 99.5:
        p = 99.5
    cuota_justa = 100.0 / p
    return round(max(1.01, cuota_justa * (1 - margen)), 2)


def ajustar_fecha_mostrar(utc_iso):
    try:
        s = utc_iso.replace("Z", "+00:00")
        dt = datetime.fromisoformat(s)
        return (dt - timedelta(hours=4)).strftime("%d/%m %H:%M")
    except Exception:
        return "?"


def ajustar_fecha_iso(utc_iso):
    try:
        s = utc_iso.replace("Z", "+00:00")
        dt = datetime.fromisoformat(s)
        return (dt - timedelta(hours=4)).strftime("%H:%M")
    except Exception:
        return "?"


# ============================================================================
# NORMALIZACIÓN DE NOMBRES
# ============================================================================
def _strip_accents(s):
    return ''.join(c for c in unicodedata.normalize('NFD', s)
                   if unicodedata.category(c) != 'Mn')


ALIASES = {
    'man utd': 'manchester united', 'man united': 'manchester united',
    'man city': 'manchester city', 'newcastle': 'newcastle united',
    'spurs': 'tottenham hotspur', 'tottenham': 'tottenham hotspur',
    'wolves': 'wolverhampton', 'west ham': 'west ham united',
    'brighton': 'brighton hove albion', 'nottm forest': 'nottingham forest',
    'barca': 'barcelona', 'atleti': 'atletico madrid', 'betis': 'real betis',
    'athletic': 'athletic bilbao', 'sociedad': 'real sociedad',
    'inter': 'inter milan', 'milan': 'ac milan', 'juve': 'juventus',
    'bayern': 'bayern munich', 'dortmund': 'borussia dortmund',
    'bvb': 'borussia dortmund', 'leverkusen': 'bayer leverkusen',
    'gladbach': 'borussia monchengladbach', 'frankfurt': 'eintracht frankfurt',
    'wolfsburg': 'vfl wolfsburg', 'stuttgart': 'vfb stuttgart',
    'psg': 'paris saint germain', 'marseille': 'olympique marseille',
    'lyon': 'olympique lyonnais', 'monaco': 'as monaco',
    'sporting': 'sporting cp', 'porto': 'fc porto', 'benfica': 'sl benfica',
    'braga': 'sc braga', 'psv': 'psv eindhoven',
    'sassuolo calcio': 'sassuolo', 'us lecce': 'lecce', 'us sassuolo': 'sassuolo',
}


def _normalizar_nombre(s):
    if not s:
        return ""
    s = _strip_accents(s).lower().strip()
    for ch in ['.', ',', "'", '’', '·', '/']:
        s = s.replace(ch, ' ')
    s = ' '.join(s.split())
    for prefix in ['fc ', 'cf ', 'sc ', 'as ', 'ac ', 'ss ', 'ssc ',
                   'ud ', 'cd ', 'rc ', 'rcd ', 'us ']:
        if s.startswith(prefix):
            s = s[len(prefix):]
            break
    for suffix in [' fc', ' cf', ' sc', ' afc', ' ac', ' fk', ' bk', ' calcio']:
        if s.endswith(suffix):
            s = s[:-len(suffix)]
            break
    s = s.strip()
    if s in ALIASES:
        s = ALIASES[s]
    return s


def _nombres_coinciden(a, b):
    if not a or not b:
        return False
    if a == b:
        return True
    if len(a) >= 4 and a in b:
        return True
    if len(b) >= 4 and b in a:
        return True
    wa, wb = a.split(), b.split()
    if len(wa) >= 2 and len(wb) >= 2 and wa[0] == wb[0] and wa[-1] == wb[-1]:
        return True
    return False


# ============================================================================
# MODELO DIXON-COLES + MONTECARLO
# ============================================================================
class ModeloMonteCarlo:
    """Genera cuotas para todos los mercados de goles."""

    def __init__(self, n=N_SIMULACIONES):
        self.n = n

    @staticmethod
    def _dc_matrix(lam_l, lam_v, rho=RHO_DC, maxg=8):
        pl = np.array([poisson_pmf(i, lam_l) for i in range(maxg + 1)])
        pv = np.array([poisson_pmf(i, lam_v) for i in range(maxg + 1)])
        P = np.outer(pl, pv)
        # Corrección Dixon-Coles
        P[0, 0] *= (1 - lam_l * lam_v * rho)
        P[0, 1] *= (1 + lam_l * rho)
        P[1, 0] *= (1 + lam_v * rho)
        P[1, 1] *= (1 - rho)
        P = np.clip(P, 0, None)
        s = P.sum()
        return P / s if s > 0 else np.ones_like(P) / P.size

    def ejecutar(self, stats_local, stats_visitante, factor_localia=0.45):
        """
        stats_local / stats_visitante: dicts con:
          - goles_favor, goles_contra (promedios)
          - gf_local / gc_local (solo para local)
          - gf_visit / gc_visit (solo para visitante)
          - factor_forma (0-1)
          - factor_posicion (0-1)
        """
        sl = stats_local
        sv = stats_visitante

        # xG base: 58% propio ataque + 42% defensa rival
        xg_l = sl.get('goles_favor', 1.3) * 0.58 + sv.get('goles_contra', 1.3) * 0.42 + 0.10
        xg_v = sv.get('goles_favor', 1.1) * 0.58 + sl.get('goles_contra', 1.1) * 0.42 + 0.10

        # Factor forma
        ff_l = sl.get('factor_forma', 0.5)
        ff_v = sv.get('factor_forma', 0.5)
        xg_l *= (0.75 + ff_l * 0.50)
        xg_v *= (0.75 + ff_v * 0.50)

        # Factor posición
        if 'factor_posicion' in sl:
            xg_l *= (0.88 + sl['factor_posicion'] * 0.24)
        if 'factor_posicion' in sv:
            xg_v *= (0.88 + sv['factor_posicion'] * 0.24)

        # Específicos local/visitante
        if 'gf_local' in sl and sl['gf_local'] > 0:
            xg_l = (xg_l + sl['gf_local'] * 0.5) / 1.5
        if 'gf_visit' in sv and sv['gf_visit'] > 0:
            xg_v = (xg_v + sv['gf_visit'] * 0.5) / 1.5

        # Ventaja de jugar en casa
        xg_l *= (1 + factor_localia * 0.10)

        # Clamps
        xg_l = max(0.25, min(4.0, xg_l))
        xg_v = max(0.25, min(4.0, xg_v))

        # Simulación
        P = self._dc_matrix(xg_l, xg_v)
        flat = P.flatten()
        idx = np.random.choice(len(flat), size=self.n, p=flat)
        ft_l, ft_v = np.unravel_index(idx, P.shape)

        return self._calcular_mercados(ft_l, ft_v, xg_l, xg_v)

    def _calcular_mercados(self, ft_l, ft_v, xg_l, xg_v):
        """Devuelve dict con probabilidades (0-100) de todos los mercados."""
        ft_t = ft_l + ft_v

        def pct(arr):
            return float(np.mean(arr)) * 100

        probs = {
            # 1X2
            '1': pct(ft_l > ft_v),
            'X': pct(ft_l == ft_v),
            '2': pct(ft_l < ft_v),
            # Doble oportunidad
            '1X': pct(ft_l >= ft_v),
            '12': pct(ft_l != ft_v),
            'X2': pct(ft_l <= ft_v),
            # BTTS
            'btts_si': pct((ft_l > 0) & (ft_v > 0)),
            'btts_no': pct((ft_l == 0) | (ft_v == 0)),
            # Total goles
            'over_05': pct(ft_t > 0.5), 'under_05': pct(ft_t < 0.5),
            'over_15': pct(ft_t > 1.5), 'under_15': pct(ft_t < 1.5),
            'over_25': pct(ft_t > 2.5), 'under_25': pct(ft_t < 2.5),
            'over_35': pct(ft_t > 3.5), 'under_35': pct(ft_t < 3.5),
            'over_45': pct(ft_t > 4.5), 'under_45': pct(ft_t < 4.5),
            'over_55': pct(ft_t > 5.5), 'under_55': pct(ft_t < 5.5),
            # Goles local
            'local_over_05': pct(ft_l > 0.5), 'local_under_05': pct(ft_l < 0.5),
            'local_over_15': pct(ft_l > 1.5), 'local_under_15': pct(ft_l < 1.5),
            'local_over_25': pct(ft_l > 2.5), 'local_under_25': pct(ft_l < 2.5),
            # Goles visitante
            'visit_over_05': pct(ft_v > 0.5), 'visit_under_05': pct(ft_v < 0.5),
            'visit_over_15': pct(ft_v > 1.5), 'visit_under_15': pct(ft_v < 1.5),
            'visit_over_25': pct(ft_v > 2.5), 'visit_under_25': pct(ft_v < 2.5),
            # DNB
            'dnb_local': pct(ft_l > ft_v) / max(pct(ft_l != ft_v) / 100, 0.001),
            'dnb_visit': pct(ft_v > ft_l) / max(pct(ft_l != ft_v) / 100, 0.001),
            # Hándicap -1
            'ah_l_m1': pct((ft_l - ft_v) >= 2),
            'ah_v_m1': pct((ft_v - ft_l) >= 2),
            # Win to nil
            'win_nil_local': pct((ft_l > 0) & (ft_v == 0)),
            'win_nil_visit': pct((ft_v > 0) & (ft_l == 0)),
            # Meta
            'xg_local': float(xg_l),
            'xg_visitante': float(xg_v),
            'xg_total': float(xg_l + xg_v),
            'goles_total_medio': float(np.mean(ft_t)),
        }
        return probs


# ============================================================================
# THE ODDS API (Pinnacle)
# ============================================================================
def _odds_request(url, params):
    try:
        r = requests.get(url, params=params, timeout=20)
    except Exception as e:
        return None, f"red: {e}"
    if r.status_code == 200:
        return r.json(), None
    if r.status_code == 401:
        return None, "401 key inválida"
    if r.status_code == 429:
        return None, "429 rate limit"
    if r.status_code == 422:
        try:
            body = r.json()
            return None, f"422 {body}"
        except Exception:
            return None, f"422 {r.text[:300]}"
    return None, f"{r.status_code} {r.text[:300]}"


def _extraer_cuotas_pinnacle(casa_bm, home_norm, away_norm):
    """Extrae solo 1X2 y O/U 2.5 de Pinnacle. Lo demás lo pone el modelo."""
    out = {}
    if not casa_bm:
        return out
    for market in casa_bm.get("markets", []):
        key = market.get("key")
        if key == "h2h":
            for o in market.get("outcomes", []):
                name_norm = _normalizar_nombre(o.get("name", ""))
                price = o.get("price")
                if not price:
                    continue
                if _nombres_coinciden(home_norm, name_norm):
                    out["1"] = price
                elif _nombres_coinciden(away_norm, name_norm):
                    out["2"] = price
                elif "draw" in name_norm or "empate" in name_norm:
                    out["X"] = price
        elif key == "totals":
            for o in market.get("outcomes", []):
                point = o.get("point")
                price = o.get("price")
                name = (o.get("name") or "").lower()
                if not price or point is None:
                    continue
                if point == 2.5:
                    if "over" in name:
                        out["over_25"] = price
                    elif "under" in name:
                        out["under_25"] = price
    return out


def obtener_cuotas_pinnacle(liga_fd, equipo_local, equipo_visitante, cache_get, cache_set):
    """Devuelve dict con 1, X, 2, over_25, under_25 de Pinnacle (con margen) o None."""
    if not ODDS_API_KEY:
        return None
    liga_odds = LIGAS_ODDS.get(liga_fd)
    if not liga_odds:
        return None

    home_norm = _normalizar_nombre(equipo_local)
    away_norm = _normalizar_nombre(equipo_visitante)
    if not home_norm or not away_norm:
        return None

    cache_key = f"odds_pinnacle_{liga_odds}_{home_norm}_{away_norm}"
    cached = cache_get(cache_key, TTL_CUOTAS)
    if cached is not None:
        return cached

    url = f"https://api.the-odds-api.com/v4/sports/{liga_odds}/odds"
    params = {
        "apiKey": ODDS_API_KEY,
        "regions": ODDS_REGION,
        "markets": ODDS_MERCADOS,
        "bookmakers": ODDS_BOOKMAKER,
        "oddsFormat": "decimal",
    }
    data, err = _odds_request(url, params)

    if data is None and err and err.startswith("422"):
        params["markets"] = ODDS_MERCADOS_FALLBACK
        data, err = _odds_request(url, params)

    if data is None or not data:
        return None

    for match in data:
        api_home = _normalizar_nombre(match.get("home_team", ""))
        api_away = _normalizar_nombre(match.get("away_team", ""))
        if not _nombres_coinciden(home_norm, api_home):
            continue
        if not _nombres_coinciden(away_norm, api_away):
            continue

        bms = match.get("bookmakers", [])
        pinn = next((bm for bm in bms if bm.get("key") == ODDS_BOOKMAKER), None)
        if not pinn:
            continue

        raw = _extraer_cuotas_pinnacle(pinn, home_norm, away_norm)
        if not raw:
            continue

        # Aplicar margen de casa a las cuotas de Pinnacle
        finales = {}
        for k, v in raw.items():
            if v and v > 1:
                finales[k] = round(v * (1 - CASA_MARGEN), 2)

        cache_set(cache_key, finales)
        log(f"💰 Pinnacle: {equipo_local} vs {equipo_visitante} → {list(finales.keys())}")
        return finales

    return None


# ============================================================================
# FOOTBALL-DATA (stats de equipo)
# ============================================================================
def _get_fd(endpoint, params=None, ttl=3600):
    key = endpoint + "?" + "&".join(f"{k}={v}" for k, v in sorted((params or {}).items()))
    c = cache_get(key, ttl)
    if c is not None:
        return c
    global _last_call
    d = time.time() - _last_call
    if d < 6:
        time.sleep(6 - d)

    token = (FD_KEY or "").strip()
    if not token:
        raise Exception("FOOTBALL_DATA_KEY vacío")
    headers = {"X-Auth-Token": token}

    try:
        r = requests.get(f"{BASE}/{endpoint}", headers=headers, params=params, timeout=20)
    except requests.RequestException as e:
        raise Exception(f"Red: {e}")
    _last_call = time.time()
    if r.status_code == 429:
        raise Exception("Rate limit")
    if r.status_code != 200:
        raise Exception(f"API {r.status_code}")
    data = r.json()
    cache_set(key, data)
    return data


def get_partidos_por_jornada(cid, limite=10):
    hoy = date.today().isoformat()
    try:
        h = _get_fd(f"competitions/{cid}/matches",
                    {"dateFrom": hoy, "dateTo": hoy}, ttl=TTL_FIXTURES)
        ph = h.get('matches', [])
        if ph:
            ph.sort(key=lambda x: x['utcDate'])
            return ph[:limite], "hoy"
    except Exception:
        pass
    hasta = (date.today() + timedelta(days=90)).isoformat()
    f = _get_fd(f"competitions/{cid}/matches",
                {"dateFrom": hoy, "dateTo": hasta}, ttl=TTL_FIXTURES)
    todos = f.get('matches', [])
    futuros = [m for m in todos if m.get('status') in ('SCHEDULED', 'TIMED')]
    if not futuros:
        return [], "sin partidos"
    mds = [m.get('matchday') for m in futuros if m.get('matchday') is not None]
    if mds:
        p = min(mds)
        j = [m for m in futuros if m.get('matchday') == p]
        j.sort(key=lambda x: x['utcDate'])
        return j[:limite], f"jornada {p}"
    futuros.sort(key=lambda x: x['utcDate'])
    return futuros[:limite], "próximos"


def _get_match(mid):
    try:
        d = _get_fd(f"matches/{mid}", ttl=60)
        if isinstance(d, dict) and 'homeTeam' in d:
            return d
        if isinstance(d, dict) and d.get('matches'):
            return d['matches'][0]
        return None
    except Exception:
        return None


def obtener_matches_equipo(tid, cid, limite=20):
    key = f"teams/{tid}/matches?cid={cid}&limit={limite}"
    c = cache_get(key, TTL_TEAM_MATCHES)
    if c is not None:
        return c.get('matches', []) if isinstance(c, dict) else c
    global _last_call
    d = time.time() - _last_call
    if d < 6:
        time.sleep(6 - d)
    token = (FD_KEY or "").strip()
    try:
        r = requests.get(f"{BASE}/teams/{tid}/matches",
                         headers={"X-Auth-Token": token},
                         params={"competitions": cid, "status": "FINISHED", "limit": limite},
                         timeout=20)
    except requests.RequestException as e:
        raise Exception(f"Red: {e}")
    _last_call = time.time()
    if r.status_code != 200:
        raise Exception(f"API {r.status_code}")
    data = r.json()
    cache_set(key, data)
    return data.get('matches', [])


def obtener_standings(cid):
    key = f"standings/{cid}"
    c = cache_get(key, 3600)
    if c is not None:
        return c
    return _get_fd(f"competitions/{cid}/standings", ttl=3600)


def stats_desde_matches(matches, tid, cond):
    """Calcula stats ponderadas por recencia."""
    ms = [m for m in matches if m.get('status') == 'FINISHED'
          and tid in (m['homeTeam']['id'], m['awayTeam']['id'])]
    ms.sort(key=lambda x: x.get('utcDate', ''), reverse=True)
    if cond == 'home':
        ms = [m for m in ms if m['homeTeam']['id'] == tid]
    elif cond == 'away':
        ms = [m for m in ms if m['awayTeam']['id'] == tid]
    if not ms:
        return None

    tw = w_gf = w_gc = w_pts = 0
    for i, m in enumerate(ms):
        w = math.exp(-i / 5.0)
        tw += w
        ft = m.get('score', {}).get('fullTime', {}) or {}
        fh = ft.get('home', 0) or 0
        fa = ft.get('away', 0) or 0
        es_local = m['homeTeam']['id'] == tid
        if es_local:
            w_gf += w * fh
            w_gc += w * fa
            pts = 3 if fh > fa else (1 if fh == fa else 0)
        else:
            w_gf += w * fa
            w_gc += w * fh
            pts = 3 if fa > fh else (1 if fa == fh else 0)
        w_pts += w * pts

    last5 = ms[:5]
    form_pts = 0
    for m in last5:
        ft = m.get('score', {}).get('fullTime', {}) or {}
        fh, fa = ft.get('home', 0) or 0, ft.get('away', 0) or 0
        es_local = m['homeTeam']['id'] == tid
        if es_local:
            form_pts += 3 if fh > fa else (1 if fh == fa else 0)
        else:
            form_pts += 3 if fa > fh else (1 if fa == fh else 0)

    return {
        'partidos': len(ms),
        'goles_favor': w_gf / tw if tw else 0,
        'goles_contra': w_gc / tw if tw else 0,
        'puntos_ponderados': w_pts / tw if tw else 0,
        'factor_forma': form_pts / 15.0 if last5 else 0.5,
    }


def stats_desde_standings(standings, tid):
    for t in standings.get('standings', []):
        if t.get('type') != 'TOTAL':
            continue
        total_teams = len(t.get('table', []))
        for r in t.get('table', []):
            if r['team']['id'] == tid:
                pg = r.get('playedGames', 1) or 1
                pos = r.get('position', 10)
                fp = 1.0 - (pos - 1) / max(total_teams - 1, 1)
                form_s = r.get('form', '') or ''
                form_pts = form_s.count('W') * 3 + form_s.count('D')
                form_max = len(form_s.replace(',', '')) * 3
                ff = form_pts / form_max if form_max > 0 else 0.5
                home = r.get('home', {}) or {}
                away = r.get('away', {}) or {}
                return {
                    'partidos': pg, 'posicion': pos, 'puntos': r.get('points', 0),
                    'factor_posicion': fp, 'factor_forma': ff,
                    'goles_favor': (r.get('goalsFor', 0) or 0) / pg,
                    'goles_contra': (r.get('goalsAgainst', 0) or 0) / pg,
                    'gf_local': (home.get('goalsFor', 0) or 0) / max(home.get('playedGames', 1), 1),
                    'gc_local': (home.get('goalsAgainst', 0) or 0) / max(home.get('playedGames', 1), 1),
                    'gf_visit': (away.get('goalsFor', 0) or 0) / max(away.get('playedGames', 1), 1),
                    'gc_visit': (away.get('goalsAgainst', 0) or 0) / max(away.get('playedGames', 1), 1),
                }
    return None


def obtener_stats_equipo(tid, cid, cond):
    try:
        ms = obtener_matches_equipo(tid, cid, limite=20)
    except Exception:
        ms = []
    st = stats_desde_matches(ms, tid, cond)
    if (not st or st['partidos'] < 3) and ms:
        s_all = stats_desde_matches(ms, tid, 'all')
        if s_all:
            st = s_all
    if not st or st['partidos'] < 3:
        try:
            stand = obtener_standings(cid)
            s2 = stats_desde_standings(stand, tid)
            if s2:
                st = s2
        except Exception:
            pass
    return st


# ============================================================================
# MODELO COMPLETO: probabilidades propias + cuotas Pinnacle
# ============================================================================
def calcular_modelo_partido(info, cache_get, cache_set):
    """
    Calcula las probabilidades MonteCarlo para un partido.
    Devuelve dict con probabilidades de todos los mercados.
    """
    cid = info['liga']
    h_id = info['home_id']
    a_id = info['away_id']

    # Cache del modelo
    cache_key = f"modelo_{cid}_{h_id}_{a_id}"
    cached = cache_get(cache_key, TTL_MODELO)
    if cached is not None:
        return cached

    sl = obtener_stats_equipo(h_id, cid, 'home')
    sv = obtener_stats_equipo(a_id, cid, 'away')
    if not sl or not sv:
        raise Exception("Sin stats suficientes")

    sim = ModeloMonteCarlo(N_SIMULACIONES)
    prob = sim.ejecutar(sl, sv)

    prob['_stats_local'] = sl
    prob['_stats_visitante'] = sv

    cache_set(cache_key, prob)
    return prob


def construir_mercados(info, prob, cuotas_pinnacle):
    """
    Construye la lista de mercados disponibles.
    - 1X2 y O/U 2.5: Pinnacle si está, si no modelo.
    - Resto: modelo siempre.
    """
    def cuota(prefijo):
        """Devuelve cuota de Pinnacle si existe, si no cuota del modelo."""
        if cuotas_pinnacle and prefijo in cuotas_pinnacle:
            return cuotas_pinnacle[prefijo]
        return None

    mercados = {}

    # --- 1X2 ---
    mercados['1X2'] = {
        'titulo': '⚽ Resultado final',
        'opciones': [
            ('LOCAL', f"🏠 {info['home']}", cuota('1') or prob_a_cuota(prob['1'])),
            ('EMPATE', "🤝 Empate", cuota('X') or prob_a_cuota(prob['X'])),
            ('VISITANTE', f"✈️ {info['away']}", cuota('2') or prob_a_cuota(prob['2'])),
        ]
    }

    # --- Doble oportunidad ---
    mercados['DOBLE'] = {
        'titulo': '🔀 Doble oportunidad',
        'opciones': [
            ('1X', '1X', prob_a_cuota(prob['1X'])),
            ('12', '12', prob_a_cuota(prob['12'])),
            ('X2', 'X2', prob_a_cuota(prob['X2'])),
        ]
    }

    # --- BTTS ---
    mercados['BTTS'] = {
        'titulo': '🥅 Ambos marcan',
        'opciones': [
            ('SI', '✅ Sí', prob_a_cuota(prob['btts_si'])),
            ('NO', '❌ No', prob_a_cuota(prob['btts_no'])),
        ]
    }

    # --- O/U total goles ---
    for umbral in ['05', '15', '25', '35', '45', '55']:
        over_p = prob[f'over_{umbral}']
        under_p = prob[f'under_{umbral}']
        # Si es 2.5 y Pinnacle tiene, usar sus cuotas
        if umbral == '25':
            o_cuota = cuota('over_25') or prob_a_cuota(over_p)
            u_cuota = cuota('under_25') or prob_a_cuota(under_p)
        else:
            o_cuota = prob_a_cuota(over_p)
            u_cuota = prob_a_cuota(under_p)
        mercados[f'GOLES_{umbral}'] = {
            'titulo': f'⚽ Goles {umbral[0]}.{umbral[1]}',
            'opciones': [
                ('OVER', f'⬆️ Over {umbral[0]}.{umbral[1]}', o_cuota),
                ('UNDER', f'⬇️ Under {umbral[0]}.{umbral[1]}', u_cuota),
            ]
        }

    # --- DNB ---
    mercados['DNB'] = {
        'titulo': '💰 Draw No Bet',
        'opciones': [
            ('LOCAL', f"🏠 {info['home']}", prob_a_cuota(prob['dnb_local'])),
            ('VISITANTE', f"✈️ {info['away']}", prob_a_cuota(prob['dnb_visit'])),
        ]
    }

    # --- Hándicap -1 ---
    mercados['AH_L_M1'] = {
        'titulo': '⚖️ Hándicap Local -1',
        'opciones': [
            ('SI', 'Local gana por 2+', prob_a_cuota(prob['ah_l_m1'])),
            ('NO', 'No', prob_a_cuota(100 - prob['ah_l_m1'])),
        ]
    }
    mercados['AH_V_M1'] = {
        'titulo': '⚖️ Hándicap Visitante -1',
        'opciones': [
            ('SI', 'Visitante gana por 2+', prob_a_cuota(prob['ah_v_m1'])),
            ('NO', 'No', prob_a_cuota(100 - prob['ah_v_m1'])),
        ]
    }

    # --- Win to nil ---
    mercados['WIN_NIL'] = {
        'titulo': '🚫 Ganador a cero',
        'opciones': [
            ('LOCAL', f"🏠 {info['home']} a cero", prob_a_cuota(prob['win_nil_local'])),
            ('VISITANTE', f"✈️ {info['away']} a cero", prob_a_cuota(prob['win_nil_visit'])),
        ]
    }

    return mercados


# ============================================================================
# VERIFICACIÓN DE SELECCIONES
# ============================================================================
def verificar_seleccion(mercado, seleccion, ft_h, ft_a):
    ft_t = ft_h + ft_a
    if mercado == '1X2':
        return (ft_h > ft_a) if seleccion == 'LOCAL' else (
            (ft_h == ft_a) if seleccion == 'EMPATE' else (ft_h < ft_a))
    if mercado == 'DOBLE':
        if seleccion == '1X':
            return ft_h >= ft_a
        if seleccion == '12':
            return ft_h != ft_a
        return ft_h <= ft_a
    if mercado == 'BTTS':
        ambos = ft_h > 0 and ft_a > 0
        return ambos if seleccion == 'SI' else (not ambos)
    if mercado.startswith('GOLES_'):
        umbral = float(mercado.split('_')[1]) / 10.0
        return (ft_t > umbral) if seleccion == 'OVER' else (ft_t < umbral)
    if mercado == 'DNB':
        return (ft_h > ft_a) if seleccion == 'LOCAL' else (ft_a > ft_h)
    if mercado == 'AH_L_M1':
        return ft_h - ft_a >= 2
    if mercado == 'AH_V_M1':
        return ft_a - ft_h >= 2
    if mercado == 'WIN_NIL':
        return (ft_h > 0 and ft_a == 0) if seleccion == 'LOCAL' else (ft_a > 0 and ft_h == 0)
    return None


def obtener_estado_partido(match_id):
    key = f"estado_partido_{match_id}"
    cached = cache_get(key, TTL_ESTADO_PARTIDO)
    if cached is not None:
        return cached
    try:
        m = _get_match(match_id)
        if not m:
            return None
        status = m.get('status', 'SCHEDULED')
        ft = m.get('score', {}).get('fullTime', {}) or {}
        result = {'status': status, 'fh': ft.get('home'), 'fa': ft.get('away'),
                  'utcDate': m.get('utcDate', '')}
        cache_set(key, result)
        return result
    except Exception:
        return None


# ============================================================================
# POOL + DB
# ============================================================================
def init_pool():
    global _pool
    if not DATABASE_URL:
        raise Exception("❌ Falta DATABASE_URL")
    _pool = pool.SimpleConnectionPool(1, 15, dsn=DATABASE_URL)
    log("🔌 Pool Postgres listo")


@contextmanager
def get_conn():
    conn = _pool.getconn()
    try:
        yield conn
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        _pool.putconn(conn)


def init_db():
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""
        CREATE TABLE IF NOT EXISTS cache (key TEXT PRIMARY KEY, data TEXT, ts DOUBLE PRECISION);
        CREATE TABLE IF NOT EXISTS usuarios_aceptaron_terminos (
            user_id BIGINT PRIMARY KEY, username TEXT, aceptado_en TEXT);
        CREATE TABLE IF NOT EXISTS usuarios_casa (
            user_id BIGINT PRIMARY KEY,
            username TEXT, first_name TEXT,
            balance NUMERIC(12,2) DEFAULT 0.00 CHECK (balance >= 0),
            total_depositado NUMERIC(12,2) DEFAULT 0.00,
            total_retirado NUMERIC(12,2) DEFAULT 0.00,
            total_apostado NUMERIC(12,2) DEFAULT 0.00,
            total_ganado NUMERIC(12,2) DEFAULT 0.00,
            bloqueado BOOLEAN DEFAULT FALSE,
            creado_en TEXT);
        CREATE TABLE IF NOT EXISTS transacciones (
            id SERIAL PRIMARY KEY, user_id BIGINT NOT NULL,
            tipo TEXT NOT NULL, monto NUMERIC(12,2) NOT NULL,
            balance_antes NUMERIC(12,2), balance_despues NUMERIC(12,2),
            referencia TEXT, metadata JSONB, creado_en TEXT);
        CREATE TABLE IF NOT EXISTS depositos (
            id SERIAL PRIMARY KEY, user_id BIGINT NOT NULL, username TEXT,
            monto NUMERIC(12,2), screenshot_file_id TEXT,
            estado TEXT DEFAULT 'pendiente',
            admin_id BIGINT, admin_username TEXT, motivo TEXT,
            creado_en TEXT, resuelto_en TEXT);
        CREATE TABLE IF NOT EXISTS retiros (
            id SERIAL PRIMARY KEY, user_id BIGINT NOT NULL, username TEXT,
            monto NUMERIC(12,2), metodo TEXT, datos TEXT,
            estado TEXT DEFAULT 'pendiente',
            admin_id BIGINT, admin_username TEXT, motivo TEXT,
            creado_en TEXT, resuelto_en TEXT);
        CREATE TABLE IF NOT EXISTS apuestas_casa (
            id SERIAL PRIMARY KEY, user_id BIGINT NOT NULL, username TEXT,
            match_id INTEGER, casa_ancla TEXT,
            liga TEXT, liga_nombre TEXT, local TEXT, visitante TEXT, fecha TEXT,
            mercado TEXT, seleccion TEXT, cuota NUMERIC(8,3), stake NUMERIC(12,2),
            ganancia_potencial NUMERIC(12,2),
            estado TEXT DEFAULT 'pendiente',
            resultado_real TEXT, verificado_en TEXT, creado_en TEXT);
        CREATE TABLE IF NOT EXISTS competiciones_pais (
            id SERIAL PRIMARY KEY, pais TEXT, competicion_fd_id TEXT,
            competicion_nombre TEXT, activa BOOLEAN DEFAULT TRUE, orden INTEGER DEFAULT 0);
        """)
        cur.execute("SELECT COUNT(*) FROM competiciones_pais")
        if cur.fetchone()[0] == 0:
            seed = [
                ('🇪🇸 España', '2014', 'La Liga', 1),
                ('🇬🇧 Inglaterra', '2021', 'Premier League', 2),
                ('🇮🇹 Italia', '2019', 'Serie A', 3),
                ('🇩🇪 Alemania', '2002', 'Bundesliga', 4),
                ('🇫🇷 Francia', '2015', 'Ligue 1', 5),
                ('🇵🇹 Portugal', '2017', 'Primeira Liga', 6),
                ('🇳🇱 Holanda', '2003', 'Eredivisie', 7),
            ]
            for s in seed:
                cur.execute("""INSERT INTO competiciones_pais
                    (pais, competicion_fd_id, competicion_nombre, orden)
                    VALUES (%s,%s,%s,%s)""", s)
    log("✅ Tablas verificadas")


# ============================================================================
# CACHE
# ============================================================================
def cache_get(key, ttl):
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("SELECT data,ts FROM cache WHERE key=%s", (key,))
        row = cur.fetchone()
    if not row:
        return None
    if time.time() - row[1] > ttl:
        return None
    try:
        return json.loads(row[0])
    except Exception:
        return None


def cache_set(key, data):
    with get_conn() as conn:
        conn.cursor().execute("""INSERT INTO cache (key,data,ts) VALUES (%s,%s,%s)
            ON CONFLICT (key) DO UPDATE SET data=EXCLUDED.data, ts=EXCLUDED.ts""",
            (key, json.dumps(data, default=str), time.time()))


# ============================================================================
# TÉRMINOS
# ============================================================================
_TYC_CACHE, _TYC_LOCK = {}, threading.Lock()


def ha_aceptado_terminos(user_id):
    if ADMIN_ID and user_id == ADMIN_ID:
        return True
    with _TYC_LOCK:
        if user_id in _TYC_CACHE:
            return _TYC_CACHE[user_id]
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("SELECT 1 FROM usuarios_aceptaron_terminos WHERE user_id=%s", (user_id,))
        ok = cur.fetchone() is not None
    with _TYC_LOCK:
        _TYC_CACHE[user_id] = ok
    return ok


def registrar_aceptacion_terminos(user_id, username):
    with get_conn() as conn:
        conn.cursor().execute("""INSERT INTO usuarios_aceptaron_terminos
            (user_id, username, aceptado_en) VALUES (%s,%s,%s)
            ON CONFLICT (user_id) DO UPDATE SET aceptado_en = EXCLUDED.aceptado_en""",
            (user_id, username, datetime.now().isoformat()))
    with _TYC_LOCK:
        _TYC_CACHE[user_id] = True


TEXTO_TERMINOS = (
    "👋 Hola, soy <b>Max</b>.\n\n"
    "Esta es una <b>beta cerrada</b> de la casa de apuestas MaxStats.\n\n"
    "📊 <b>1. Cómo funciona</b>\n"
    "Cuotas reales de Pinnacle (The Odds API) + modelo propio MonteCarlo "
    "(Dixon-Coles) para mercados de goles. Margen de casa: 6%.\n\n"
    "💵 <b>2. Dinero</b>\n"
    "Depósitos por transferencia, aprobados manualmente por un admin. Retiros igual.\n\n"
    "⚠️ <b>3. Riesgo real</b>\n"
    "Las apuestas conllevan riesgo. Apuesta solo lo que puedas perder.\n\n"
    "🚫 <b>4. Beta cerrada</b>\n"
    "Solo usuarios invitados pueden participar.\n\n"
    "⚖️ <b>5. Responsabilidad</b>\n"
    "Debes ser mayor de edad. No nos hacemos responsables de pérdidas.\n\n"
    "━━━━━━━━━━━━━━━━━━━━\n\n"
    "✅ Si aceptas, pulsa el botón."
)


# ============================================================================
# WALLET
# ============================================================================
def get_o_crear_usuario(user_id, username=None, first_name=None):
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""INSERT INTO usuarios_casa (user_id, username, first_name, creado_en)
            VALUES (%s,%s,%s,%s)
            ON CONFLICT (user_id) DO UPDATE
            SET username = COALESCE(EXCLUDED.username, usuarios_casa.username),
                first_name = COALESCE(EXCLUDED.first_name, usuarios_casa.first_name)
            RETURNING balance, bloqueado""",
            (user_id, username, first_name, datetime.now().isoformat()))
        return cur.fetchone()


def get_balance(user_id):
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("SELECT balance, bloqueado FROM usuarios_casa WHERE user_id=%s", (user_id,))
        row = cur.fetchone()
        return row if row else (Decimal("0.00"), True)


def _lock_user(conn, user_id):
    cur = conn.cursor()
    cur.execute("SELECT balance FROM usuarios_casa WHERE user_id=%s FOR UPDATE", (user_id,))
    row = cur.fetchone()
    if not row:
        raise Exception("Usuario no existe")
    return Decimal(str(row[0]))


def aplicar_transaccion(user_id, tipo, monto, referencia=None, metadata=None):
    monto = Decimal(str(monto)).quantize(Decimal("0.01"))
    if monto <= 0:
        return False, None, "Monto inválido"
    with get_conn() as conn:
        cur = conn.cursor()
        antes = _lock_user(conn, user_id)
        if tipo in ("deposito", "ganancia", "reembolso"):
            despues = antes + monto
        elif tipo in ("retiro", "stake"):
            if antes < monto:
                return False, None, "Saldo insuficiente"
            despues = antes - monto
        else:
            return False, None, f"Tipo desconocido: {tipo}"

        cur.execute("UPDATE usuarios_casa SET balance=%s WHERE user_id=%s", (despues, user_id))
        cur.execute("""INSERT INTO transacciones
            (user_id, tipo, monto, balance_antes, balance_despues, referencia, metadata, creado_en)
            VALUES (%s,%s,%s,%s,%s,%s,%s,%s)""",
            (user_id, tipo, monto, antes, despues, referencia,
             json.dumps(metadata or {}, default=str), datetime.now().isoformat()))

        if tipo == "deposito":
            cur.execute("UPDATE usuarios_casa SET total_depositado=total_depositado+%s WHERE user_id=%s",
                        (monto, user_id))
        elif tipo == "retiro":
            cur.execute("UPDATE usuarios_casa SET total_retirado=total_retirado+%s WHERE user_id=%s",
                        (monto, user_id))
        elif tipo == "stake":
            cur.execute("UPDATE usuarios_casa SET total_apostado=total_apostado+%s WHERE user_id=%s",
                        (monto, user_id))
        elif tipo == "ganancia":
            cur.execute("UPDATE usuarios_casa SET total_ganado=total_ganado+%s WHERE user_id=%s",
                        (monto, user_id))
        return True, despues, None


def historial_transacciones(user_id, limite=15):
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""SELECT tipo, monto, balance_despues, referencia, creado_en
            FROM transacciones WHERE user_id=%s ORDER BY id DESC LIMIT %s""",
            (user_id, limite))
        return cur.fetchall()


# ============================================================================
# IA SOPORTE
# ============================================================================
def init_llm():
    global _llm_model
    if not GEMINI_KEY or not GENAI_DISPONIBLE:
        log("⚠️ IA no configurada")
        return
    try:
        genai.configure(api_key=GEMINI_KEY)
    except Exception as e:
        log(f"⚠️ IA config: {e}")
        return
    for nombre in ['gemini-2.0-flash', 'gemini-2.5-flash', 'gemini-flash-latest']:
        try:
            model = genai.GenerativeModel(nombre)
            test = model.generate_content("Di solo: ok")
            if test and test.text:
                _llm_model = model
                log(f"🧠 IA lista con {nombre}")
                return
        except Exception as e:
            log(f"⚠️ Modelo {nombre}: {str(e)[:80]}")
    _llm_model = None


SYSTEM_PROMPT = """Eres Max, el asistente de MaxStats, una casa de apuestas en Telegram.

FUNCIONALIDADES:
- Apostar: menú → país → liga → partido → mercado → selección → stake.
- Mi Dinero → Depositar (transferencia + captura al grupo admin) / Retirar.
- Mis Apuestas: historial y estado en vivo.
- Cuotas: Pinnacle + modelo propio MonteCarlo (Dixon-Coles) para goles.
- Margen de casa: {MARGEN:.0f}%.

REGLAS:
- Depósito mínimo: {DEP_MIN:.0f} CUP. Retiro mínimo: {RET_MIN:.0f} CUP.
- Depósitos se aprueban manualmente por un admin (5–30 min).
- Apuestas se liquidan automáticamente al finalizar el partido (90 min).
- Mercados: 1X2, doble oportunidad, O/U 0.5–5.5, BTTS, DNB, hándicap.
- No prometas ganancias. No inventes cuotas.
- Si el usuario pide algo que no puedes hacer, dile que contacte a soporte humano.
- Sé breve (máx 80 palabras), amable, en español.

CONTEXTO DEL USUARIO:
- user_id: {USER_ID}
- saldo: {SALDO} CUP
- apuestas pendientes: {PENDIENTES}
"""


async def responder_consulta(update, context):
    user = update.effective_user
    texto = (update.message.text or "").strip()
    if not texto or texto.startswith("/"):
        return
    if fl(user.id).get("paso"):
        return

    balance, _ = get_balance(user.id)
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*) FROM apuestas_casa WHERE user_id=%s AND estado='pendiente'", (user.id,))
        pendientes = cur.fetchone()[0]

    if not _llm_model:
        await update.message.reply_text("💬 IA no disponible. Prueba /start o /menu.")
        return

    prompt = SYSTEM_PROMPT.format(
        MARGEN=CASA_MARGEN * 100,
        DEP_MIN=DEPOSITO_MIN, RET_MIN=RETIRO_MIN,
        USER_ID=user.id, SALDO=float(balance), PENDIENTES=pendientes,
    ) + f"\n\nUSUARIO PREGUNTA: {texto}"

    try:
        resp = _llm_model.generate_content(prompt)
        out = (resp.text or "").strip()[:4000]
        await update.message.reply_text(out,
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🏠 Menú", callback_data="menu:main")]]))
    except Exception as e:
        log(f"⚠️ AI support: {e}")
        await update.message.reply_text("💬 Ups, no pude procesar eso.")


# ============================================================================
# ESTADO DE FLUJOS
# ============================================================================
STATE = {}
FLOW = {}


def st(uid):
    if uid not in STATE:
        STATE[uid] = {}
    return STATE[uid]


def fl(uid):
    if uid not in FLOW:
        FLOW[uid] = {}
    return FLOW[uid]


# ============================================================================
# MIDDLEWARE
# ============================================================================
async def auth_middleware(update, context):
    user = update.effective_user
    if not user:
        raise ApplicationHandlerStop

    if BETA_CERRADA and user.id not in BETA_WHITELIST and user.id != ADMIN_ID:
        if update.message:
            await update.message.reply_text(
                "🚫 Este bot está en <b>beta cerrada</b>.\n\nPide acceso al administrador.",
                parse_mode="HTML")
        raise ApplicationHandlerStop

    try:
        if not ha_aceptado_terminos(user.id):
            if update.message and update.message.text and update.message.text.startswith("/aceptar"):
                registrar_aceptacion_terminos(user.id, user.username)
                await update.message.reply_text("✅ <b>Perfecto.</b> Escribe /start.", parse_mode="HTML")
                raise ApplicationHandlerStop
            if update.callback_query and update.callback_query.data:
                if update.callback_query.data.startswith("tyc:"):
                    return
            if update.callback_query:
                await update.callback_query.answer("Primero acepta los términos", show_alert=True)
                raise ApplicationHandlerStop
            if update.effective_chat and update.effective_chat.type == "private":
                await enviar_terminos(update, context)
                raise ApplicationHandlerStop
            raise ApplicationHandlerStop
    except ApplicationHandlerStop:
        raise
    except Exception as e:
        log(f"⚠️ T&C: {e}")
    return


async def enviar_terminos(update, context):
    kb = [[InlineKeyboardButton("✅ Acepto", callback_data="tyc:aceptar")]]
    if update.message:
        await update.message.reply_text(TEXTO_TERMINOS, parse_mode="HTML",
                                          reply_markup=InlineKeyboardMarkup(kb))
    else:
        await update.callback_query.edit_message_text(TEXTO_TERMINOS, parse_mode="HTML",
                                                        reply_markup=InlineKeyboardMarkup(kb))


# ============================================================================
# MENÚ
# ============================================================================
def _menu_kb(user_id):
    return [
        [InlineKeyboardButton("⚽ Apostar", callback_data="bet:paises"),
         InlineKeyboardButton("💵 Mi Dinero", callback_data="money:main")],
        [InlineKeyboardButton("📊 Mis Apuestas", callback_data="bets:list"),
         InlineKeyboardButton("💬 Ayuda", callback_data="help:ai")],
    ]


async def cmd_start(update, context):
    user = update.effective_user
    get_o_crear_usuario(user.id, user.username, user.first_name)
    balance, _ = get_balance(user.id)
    await update.message.reply_text(
        f"🏠 <b>Menú Principal</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"💼 Saldo: <b>{float(balance):.2f} CUP</b>\n\n"
        f"¿Qué quieres hacer?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(_menu_kb(user.id)))


async def cmd_menu(update, context):
    await cmd_start(update, context)


async def tyc_cb(update, context):
    q = update.callback_query
    user = q.from_user
    if not q.data.startswith("tyc:aceptar"):
        await q.answer()
        return
    try:
        registrar_aceptacion_terminos(user.id, user.username)
    except Exception as e:
        log(f"⚠️ {e}")
        await q.answer("Error", show_alert=True)
        return
    await q.answer("✅ Aceptado")
    get_o_crear_usuario(user.id, user.username, user.first_name)
    balance, _ = get_balance(user.id)
    await q.edit_message_text(
        f"✅ <b>¡Perfecto!</b>\n\n"
        f"🏠 <b>Menú Principal</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"💼 Saldo: <b>{float(balance):.2f} CUP</b>\n\n"
        f"¿Qué quieres hacer?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(_menu_kb(user.id)))


async def menu_main_cb(update, context):
    q = update.callback_query
    await q.answer()
    balance, _ = get_balance(q.from_user.id)
    await q.edit_message_text(
        f"🏠 <b>Menú Principal</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"💼 Saldo: <b>{float(balance):.2f} CUP</b>\n\n"
        f"¿Qué quieres hacer?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(_menu_kb(q.from_user.id)))


async def cmd_terminos(update, context):
    await enviar_terminos(update, context)


# ============================================================================
# FLUJO APOSTAR
# ============================================================================
async def bet_paises_cb(update, context):
    q = update.callback_query
    await q.answer()
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""SELECT pais, MIN(id) FROM competiciones_pais
            WHERE activa=TRUE GROUP BY pais ORDER BY MIN(orden)""")
        paises = cur.fetchall()
    if not paises:
        await q.edit_message_text("⚠️ No hay competiciones configuradas.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data="menu:main")]]))
        return

    kb = []
    for i in range(0, len(paises), 2):
        row = [InlineKeyboardButton(p[0], callback_data=f"bet:pais:{p[0]}")
               for p in paises[i:i+2]]
        kb.append(row)
    kb.append([InlineKeyboardButton("⬅️ Volver", callback_data="menu:main")])
    await q.edit_message_text("⚽ <b>Apostar</b>\n\n🌍 Elige un país:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def bet_pais_cb(update, context):
    q = update.callback_query
    await q.answer()
    pais = q.data.split(":", 2)[2]
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""SELECT competicion_fd_id, competicion_nombre
            FROM competiciones_pais WHERE pais=%s AND activa=TRUE ORDER BY orden""",
            (pais,))
        ligas = cur.fetchall()

    kb = []
    for i in range(0, len(ligas), 2):
        row = [InlineKeyboardButton(f"🏆 {l[1]}", callback_data=f"bet:liga:{l[0]}")
               for l in ligas[i:i+2]]
        kb.append(row)
    kb.append([InlineKeyboardButton("⬅️ Volver", callback_data="bet:paises")])
    await q.edit_message_text(f"⚽ <b>{esc(pais)}</b>\n\nElige una liga:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def bet_liga_cb(update, context):
    q = update.callback_query
    await q.answer()
    cid = q.data.split(":", 2)[2]
    st(q.from_user.id)["liga"] = cid
    await q.edit_message_text("⏳ Buscando partidos...", parse_mode="HTML")

    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""SELECT competicion_nombre FROM competiciones_pais
            WHERE competicion_fd_id=%s""", (cid,))
        row = cur.fetchone()
    if not row:
        await q.edit_message_text("❌ Liga no encontrada.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data="bet:paises")]]))
        return
    nombre_liga = row[0]

    try:
        partidos, origen = await asyncio.to_thread(get_partidos_por_jornada, cid, 15)
    except Exception as e:
        await q.edit_message_text(f"❌ {esc(str(e))}", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data="bet:paises")]]))
        return

    if not partidos:
        await q.edit_message_text(f"📭 No hay partidos disponibles ({esc(origen)}).",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data="bet:paises")]]))
        return

    st(q.from_user.id)["partidos"] = {
        str(m['id']): {
            "home": m['homeTeam'].get('name') or m['homeTeam'].get('shortName', '?'),
            "away": m['awayTeam'].get('name') or m['awayTeam'].get('shortName', '?'),
            "home_id": m['homeTeam']['id'],
            "away_id": m['awayTeam']['id'],
            "utc": m['utcDate'],
            "liga": nombre_liga,
            "fd_cid": cid,
        } for m in partidos
    }

    kb = []
    for m in partidos:
        h = m['homeTeam'].get('name') or m['homeTeam'].get('shortName', '?')
        a = m['awayTeam'].get('name') or m['awayTeam'].get('shortName', '?')
        hora = ajustar_fecha_iso(m['utcDate'])
        kb.append([InlineKeyboardButton(f"{h} vs {a} · {hora}",
                                          callback_data=f"bet:match:{m['id']}")])
    kb.append([InlineKeyboardButton("⬅️ Volver", callback_data="bet:paises")])
    await q.edit_message_text(
        f"⚽ <b>{esc(nombre_liga)}</b> — {esc(origen).capitalize()}\n\nElige un partido:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def bet_match_cb(update, context):
    """Calcula el modelo MonteCarlo + cuotas de Pinnacle y muestra mercados."""
    q = update.callback_query
    await q.answer()
    mid = q.data.split(":", 2)[2]
    partidos = st(q.from_user.id).get("partidos", {})
    info_m = partidos.get(mid)
    if not info_m:
        await q.edit_message_text("❌ Partido no encontrado.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data="bet:paises")]]))
        return

    await q.edit_message_text("⏳ Calculando modelo y buscando cuotas...", parse_mode="HTML")

    info = {
        "match_id": int(mid),
        "home_id": info_m["home_id"],
        "away_id": info_m["away_id"],
        "home": info_m["home"],
        "away": info_m["away"],
        "liga": info_m["fd_cid"],
        "liga_nombre": info_m["liga"],
        "fecha": ajustar_fecha_mostrar(info_m["utc"]),
    }

    try:
        prob = await asyncio.to_thread(calcular_modelo_partido, info, cache_get, cache_set)
    except Exception as e:
        await q.edit_message_text(
            f"❌ No pude calcular el modelo: {esc(str(e))}\n\n"
            f"Puede que falten estadísticas de algún equipo.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data=f"bet:liga:{info_m['fd_cid']}")]]))
        return

    # Intentar cuotas de Pinnacle (1X2 + O/U 2.5)
    cuotas_pinnacle = await asyncio.to_thread(
        obtener_cuotas_pinnacle, info_m["fd_cid"], info_m["home"], info_m["away"],
        cache_get, cache_set)

    # Construir mercados
    mercados = construir_mercados(info, prob, cuotas_pinnacle)

    st(q.from_user.id)["match_actual"] = info
    st(q.from_user.id)["prob"] = prob
    st(q.from_user.id)["mercados"] = mercados
    st(q.from_user.id)["cuotas_pinnacle"] = cuotas_pinnacle

    # Indicar fuente
    fuente = "Pinnacle + Modelo" if cuotas_pinnacle else "Modelo propio"
    goles_esp = prob['goles_total_medio']

    # Cabecera con datos del partido
    texto = (
        f"🎯 <b>{esc(info['home'])} vs {esc(info['away'])}</b>\n"
        f"📅 {info['fecha']} · {esc(info['liga_nombre'])}\n"
        f"📊 Goles esperados: <b>{goles_esp:.2f}</b>\n"
        f"🏦 Fuente: <i>{fuente}</i> (+{CASA_MARGEN*100:.0f}% margen)\n\n"
        f"<b>Elige un mercado:</b>"
    )

    # UI en rejilla 2 columnas
    orden_mercados = [
        '1X2', 'DOBLE', 'BTTS',
        'GOLES_05', 'GOLES_15', 'GOLES_25',
        'GOLES_35', 'GOLES_45', 'GOLES_55',
        'DNB', 'AH_L_M1', 'AH_V_M1', 'WIN_NIL',
    ]
    kb = []
    fila = []
    for tipo in orden_mercados:
        if tipo not in mercados:
            continue
        label = mercados[tipo]['titulo']
        fila.append(InlineKeyboardButton(label, callback_data=f"bet:mkt:{tipo}"))
        if len(fila) == 2:
            kb.append(fila)
            fila = []
    if fila:
        kb.append(fila)

    kb.append([InlineKeyboardButton("⬅️ Volver", callback_data=f"bet:liga:{info['liga']}")])

    await q.edit_message_text(texto, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def bet_mkt_cb(update, context):
    q = update.callback_query
    await q.answer()
    tipo = q.data.split(":", 2)[2]
    mercados = st(q.from_user.id).get("mercados", {})
    match_info = st(q.from_user.id).get("match_actual")
    if not mercados or not match_info:
        await q.edit_message_text("❌ Sesión expirada.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🏠", callback_data="menu:main")]]))
        return

    m = mercados.get(tipo)
    if not m:
        await q.edit_message_text("❌ Mercado no disponible.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data="bet:paises")]]))
        return

    st(q.from_user.id)["mercado_actual"] = tipo

    # Rejilla 2 columnas
    opciones = m['opciones']
    kb = []
    for i in range(0, len(opciones), 2):
        row = []
        for sel_id, sel_name, cuota in opciones[i:i+2]:
            label = f"{sel_name} @ {cuota:.2f}"
            if len(label) > 30:
                label = label[:28] + "…"
            row.append(InlineKeyboardButton(label, callback_data=f"bet:sel:{sel_id}"))
        kb.append(row)
    kb.append([InlineKeyboardButton("⬅️ Volver", callback_data=f"bet:match:{match_info['match_id']}")])

    await q.edit_message_text(
        f"📊 <b>{esc(m['titulo'])}</b>\n\n"
        f"{esc(match_info['home'])} vs {esc(match_info['away'])}\n\n"
        f"Elige una selección:",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def bet_sel_cb(update, context):
    q = update.callback_query
    await q.answer()
    runner_id = q.data.split(":", 2)[2]
    tipo = st(q.from_user.id).get("mercado_actual")
    match_info = st(q.from_user.id).get("match_actual")
    mercados = st(q.from_user.id).get("mercados", {})
    if not tipo or not match_info:
        return
    m = mercados.get(tipo)
    if not m:
        return

    opcion = next((o for o in m['opciones'] if o[0] == runner_id), None)
    if not opcion:
        return

    sel_id, sel_name, cuota = opcion
    st(q.from_user.id)["seleccion_pendiente"] = {
        "mercado": tipo,
        "seleccion": sel_id,
        "seleccion_label": sel_name,
        "cuota": cuota,
    }
    balance, _ = get_balance(q.from_user.id)
    fl(q.from_user.id)["paso"] = "stake"

    await q.edit_message_text(
        f"🎯 <b>Confirma tu apuesta</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🏆 {esc(match_info['home'])} vs {esc(match_info['away'])}\n"
        f"📊 {esc(m['titulo'])}\n"
        f"👉 {esc(sel_name)}\n"
        f"💰 Cuota: <b>{cuota:.2f}</b>\n\n"
        f"💼 Saldo: <b>{float(balance):.2f} CUP</b>\n\n"
        f"¿Cuánto quieres apostar?\n"
        f"Escribe el monto (mín {APUESTA_MIN:.0f}, máx {APUESTA_MAX:.0f} CUP).",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cancelar", callback_data="menu:main")]]))


# ============================================================================
# MI DINERO
# ============================================================================
async def money_main_cb(update, context):
    q = update.callback_query
    await q.answer()
    balance, _ = get_balance(q.from_user.id)
    kb = [
        [InlineKeyboardButton("💰 Depositar", callback_data="money:dep"),
         InlineKeyboardButton("💸 Retirar", callback_data="money:wit")],
        [InlineKeyboardButton("📜 Historial", callback_data="money:hist"),
         InlineKeyboardButton("⬅️ Volver", callback_data="menu:main")],
    ]
    await q.edit_message_text(
        f"💵 <b>Mi Dinero</b>\n\nSaldo: <b>{float(balance):.2f} CUP</b>\n\n¿Qué deseas hacer?",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb))


async def money_dep_cb(update, context):
    q = update.callback_query
    await q.answer()
    fl(q.from_user.id)["paso"] = "deposito_monto"
    await q.edit_message_text(
        f"💰 <b>Depositar</b>\n\n"
        f"¿Cuánto quieres depositar? (CUP)\n"
        f"Mín: <b>{DEPOSITO_MIN:.0f}</b> · Máx: <b>{DEPOSITO_MAX:.0f}</b>\n\n"
        f"Escribe el monto (ej: <code>500</code>)",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cancelar", callback_data="money:main")]]))


async def money_wit_cb(update, context):
    q = update.callback_query
    await q.answer()
    balance, _ = get_balance(q.from_user.id)
    if balance < RETIRO_MIN:
        await q.answer(f"Saldo mínimo {RETIRO_MIN:.0f} CUP para retirar", show_alert=True)
        return
    fl(q.from_user.id)["paso"] = "retiro_monto"
    fl(q.from_user.id)["balance_retiro"] = float(balance)
    await q.edit_message_text(
        f"💸 <b>Retirar</b>\n\n"
        f"Saldo: <b>{float(balance):.2f} CUP</b>\n"
        f"Mínimo: <b>{RETIRO_MIN:.0f} CUP</b>\n\n"
        f"¿Cuánto quieres retirar?",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cancelar", callback_data="money:main")]]))


async def money_hist_cb(update, context):
    q = update.callback_query
    await q.answer()
    rows = historial_transacciones(q.from_user.id, 15)
    if not rows:
        txt = "📜 Aún no tienes movimientos."
    else:
        txt = "📜 <b>Últimos movimientos</b>\n━━━━━━━━━━━━━━━━━━━━\n"
        emoji = {"deposito": "💰", "retiro": "💸", "stake": "🎯",
                 "ganancia": "🏆", "reembolso": "↩️"}
        for tipo, monto, saldo, ref, fecha in rows:
            e = emoji.get(tipo, "•")
            f = (fecha or "")[5:16].replace("T", " ")
            signo = "+" if tipo in ("deposito", "ganancia", "reembolso") else "−"
            txt += f"{e} {signo}{float(monto):.2f} · {f} · saldo {float(saldo):.2f}\n"
    await q.edit_message_text(txt, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️", callback_data="money:main")]]))


# ============================================================================
# MIS APUESTAS
# ============================================================================
async def bets_list_cb(update, context):
    q = update.callback_query
    await q.answer()
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""SELECT id, local, visitante, mercado, seleccion, cuota, stake,
            ganancia_potencial, estado, fecha, resultado_real
            FROM apuestas_casa WHERE user_id=%s ORDER BY id DESC LIMIT 15""",
            (q.from_user.id,))
        rows = cur.fetchall()
    if not rows:
        await q.edit_message_text(
            "📊 Aún no tienes apuestas.\n\n⚽ Empieza con <b>Apostar</b>.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("⚽ Apostar", callback_data="bet:paises")],
                [InlineKeyboardButton("🏠 Menú", callback_data="menu:main")]]))
        return

    txt = "📊 <b>Mis Apuestas</b>\n━━━━━━━━━━━━━━━━━━━━\n"
    emoji = {"pendiente": "⏳", "ganada": "✅", "perdida": "❌", "anulada": "↩️"}
    for (bid, loc, vis, mkt, sel, cuota, stake, gan_pot, estado, fecha, rr) in rows:
        e = emoji.get(estado, "•")
        txt += (f"\n{e} <b>#{bid}</b> · {esc(loc)} vs {esc(vis)}\n"
                f"   {esc(mkt)} → {esc(sel)} @ {float(cuota):.2f}\n"
                f"   Stake: {float(stake):.2f} · "
                f"{'Ganancia: ' + format(float(gan_pot), '.2f') if estado == 'pendiente' else ('Resultado: ' + (rr or '?'))}\n"
                f"   Estado: <b>{estado.upper()}</b>\n")
    await q.edit_message_text(txt, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("⚽ Nueva", callback_data="bet:paises")],
            [InlineKeyboardButton("🏠 Menú", callback_data="menu:main")]]))


# ============================================================================
# AYUDA
# ============================================================================
async def help_ai_cb(update, context):
    q = update.callback_query
    await q.answer()
    await q.edit_message_text(
        "💬 <b>Ayuda / Soporte</b>\n\n"
        "Puedo responder preguntas sobre cómo funciona el bot:\n"
        "• Cómo apostar\n• Cómo depositar/retirar\n• Estados de apuestas\n"
        "• Mercados disponibles\n• Problemas con el saldo\n\n"
        "✍️ Escríbeme tu pregunta en el chat. La IA de soporte te responderá.\n\n"
        "⚠️ Para cosas graves, contacta a un admin.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🏠 Menú", callback_data="menu:main")]]))


# ============================================================================
# HANDLERS DE TEXTO
# ============================================================================
async def flow_text_handler(update, context):
    user = update.effective_user
    paso = fl(user.id).get("paso")
    if not paso:
        return
    txt = (update.message.text or "").strip().replace(",", ".")
    try:
        monto = float(txt)
        if monto <= 0:
            raise ValueError
    except Exception:
        await update.message.reply_text("❌ Envía un número válido.")
        return

    if paso == "deposito_monto":
        if monto < DEPOSITO_MIN:
            await update.message.reply_text(f"❌ Mínimo {DEPOSITO_MIN:.0f} CUP.")
            return
        if monto > DEPOSITO_MAX:
            await update.message.reply_text(f"❌ Máximo {DEPOSITO_MAX:.0f} CUP.")
            return
        fl(user.id)["paso"] = "deposito_captura"
        fl(user.id)["monto"] = monto
        await update.message.reply_text(
            f"✅ Monto: <b>{monto:.2f} CUP</b>\n\n"
            f"📸 Ahora envía una <b>captura de pantalla</b> del comprobante.\n\n"
            f"💳 Datos de pago:\n"
            f"  Tarjeta: <code>{esc(TARJETA)}</code>\n"
            f"  Confirmación: <code>{esc(NUM_VERIFICACION)}</code>",
            parse_mode="HTML")
        return

    if paso == "retiro_monto":
        bal = fl(user.id).get("balance_retiro", 0)
        if monto < RETIRO_MIN:
            await update.message.reply_text(f"❌ Mínimo {RETIRO_MIN:.0f} CUP.")
            return
        if monto > bal:
            await update.message.reply_text(f"❌ Saldo insuficiente ({bal:.2f} CUP).")
            return
        fl(user.id)["paso"] = "retiro_datos"
        fl(user.id)["monto"] = monto
        await update.message.reply_text(
            f"✅ Monto: <b>{monto:.2f} CUP</b>\n\n"
            f"Ahora envía <b>cómo quieres recibir el dinero</b> "
            f"(tarjeta, teléfono, etc.)\n\n"
            f"Ej: <code>Tarjeta 9225 **** **** 1234</code>",
            parse_mode="HTML")
        return

    if paso == "retiro_datos":
        fl(user.id)["paso"] = "retiro_confirmar"
        fl(user.id)["datos"] = txt
        monto = fl(user.id)["monto"]
        await update.message.reply_text(
            f"💸 <b>Confirma retiro</b>\n\n"
            f"Monto: <b>{monto:.2f} CUP</b>\n"
            f"Método: {esc(txt)}\n\n"
            f"Al confirmar, un admin lo procesará manualmente.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("✅ Confirmar", callback_data="retiro:confirmar"),
                 InlineKeyboardButton("❌ Cancelar", callback_data="money:main")]]))
        return

    if paso == "stake":
        sel_p = st(user.id).get("seleccion_pendiente")
        match_info = st(user.id).get("match_actual")
        if not sel_p or not match_info:
            fl(user.id)["paso"] = None
            await update.message.reply_text("❌ Sesión expirada.")
            return
        if monto < APUESTA_MIN:
            await update.message.reply_text(f"❌ Mínimo {APUESTA_MIN:.0f} CUP.")
            return
        if monto > APUESTA_MAX:
            await update.message.reply_text(f"❌ Máximo {APUESTA_MAX:.0f} CUP.")
            return

        balance, _ = get_balance(user.id)
        if Decimal(str(monto)) > balance:
            await update.message.reply_text(f"❌ Saldo insuficiente ({float(balance):.2f} CUP).")
            return

        ok, nuevo_balance, err = aplicar_transaccion(
            user.id, "stake", monto,
            referencia="apuesta_pendiente",
            metadata={"mercado": sel_p["mercado"], "seleccion": sel_p["seleccion"],
                      "cuota": sel_p["cuota"], "match_id": match_info["match_id"]})
        if not ok:
            await update.message.reply_text(f"❌ {err}")
            return

        ganancia_pot = round(monto * sel_p["cuota"], 2)
        with get_conn() as conn:
            cur = conn.cursor()
            cur.execute("""INSERT INTO apuestas_casa
                (user_id, username, match_id, casa_ancla, liga, liga_nombre,
                 local, visitante, fecha, mercado, seleccion, cuota, stake,
                 ganancia_potencial, estado, creado_en)
                VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,'pendiente',%s)
                RETURNING id""",
                (user.id, user.username, match_info["match_id"],
                 "modelo+pin" if st(user.id).get("cuotas_pinnacle") else "modelo",
                 match_info["liga"], match_info["liga_nombre"],
                 match_info["home"], match_info["away"],
                 match_info["fecha"], sel_p["mercado"], sel_p["seleccion"],
                 Decimal(str(sel_p["cuota"])), Decimal(str(monto)), Decimal(str(ganancia_pot)),
                 datetime.now().isoformat()))
            bet_id = cur.fetchone()[0]

        with get_conn() as conn:
            conn.cursor().execute(
                "UPDATE transacciones SET referencia=%s "
                "WHERE user_id=%s AND tipo='stake' ORDER BY id DESC LIMIT 1",
                (f"apuesta:{bet_id}", user.id))

        fl(user.id)["paso"] = None
        st(user.id).pop("seleccion_pendiente", None)

        await update.message.reply_text(
            f"✅ <b>Apuesta #{bet_id} registrada</b>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"🏆 {esc(match_info['home'])} vs {esc(match_info['away'])}\n"
            f"📊 {esc(sel_p['mercado'])}\n"
            f"👉 {esc(sel_p['seleccion_label'])}\n"
            f"💰 Cuota: {sel_p['cuota']:.2f}\n\n"
            f"💵 Stake: <b>{monto:.2f} CUP</b>\n"
            f"🏆 Ganancia potencial: <b>{ganancia_pot:.2f} CUP</b>\n"
            f"💼 Nuevo saldo: <b>{float(nuevo_balance):.2f} CUP</b>\n\n"
            f"Te aviso cuando termine. ⚽",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("📊 Mis Apuestas", callback_data="bets:list")],
                [InlineKeyboardButton("🏠 Menú", callback_data="menu:main")]]))
        return


# ============================================================================
# FOTO = DEPÓSITO
# ============================================================================
async def photo_handler(update, context):
    user = update.effective_user
    paso = fl(user.id).get("paso")
    if paso != "deposito_captura":
        return
    if not update.message.photo:
        return

    monto = fl(user.id).get("monto", 0)
    file_id = update.message.photo[-1].file_id

    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""INSERT INTO depositos
            (user_id, username, monto, screenshot_file_id, estado, creado_en)
            VALUES (%s,%s,%s,%s,'pendiente',%s) RETURNING id""",
            (user.id, user.username or user.first_name, Decimal(str(monto)),
             file_id, datetime.now().isoformat()))
        dep_id = cur.fetchone()[0]

    fl(user.id)["paso"] = None
    fl(user.id).pop("monto", None)

    await update.message.reply_text(
        f"⏳ <b>Depósito en revisión</b>\n\n"
        f"🆔 #{dep_id}\n💰 {monto:.2f} CUP\n\n"
        f"Un admin lo revisará en breve.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🏠 Menú", callback_data="menu:main")]]))

    if ADMIN_GROUP_ID:
        kb = InlineKeyboardMarkup([[
            InlineKeyboardButton("✅ Aprobar", callback_data=f"dep:ok:{dep_id}"),
            InlineKeyboardButton("❌ Rechazar", callback_data=f"dep:no:{dep_id}"),
        ]])
        caption = (
            f"💵 <b>DEPÓSITO PENDIENTE</b>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"🆔 #{dep_id}\n"
            f"👤 {esc(user.username or user.first_name or 'usuario')} "
            f"(<code>{user.id}</code>)\n"
            f"💰 Monto: <b>{monto:.2f} CUP</b>\n"
            f"📅 {datetime.now().strftime('%d/%m/%Y %H:%M')}"
        )
        try:
            await context.bot.send_photo(chat_id=ADMIN_GROUP_ID, photo=file_id,
                                          caption=caption, parse_mode="HTML", reply_markup=kb)
        except Exception as e:
            log(f"⚠️ No se pudo enviar al grupo admin: {e}")


# ============================================================================
# RETIRO CONFIRMAR
# ============================================================================
async def retiro_confirmar_cb(update, context):
    q = update.callback_query
    await q.answer()
    user = q.from_user
    monto = fl(user.id).get("monto", 0)
    datos = fl(user.id).get("datos", "")
    if not monto or not datos:
        await q.edit_message_text("❌ Sesión expirada.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🏠", callback_data="menu:main")]]))
        return
    balance, _ = get_balance(user.id)
    if balance < Decimal(str(monto)):
        await q.edit_message_text("❌ Saldo insuficiente.", parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🏠", callback_data="menu:main")]]))
        return

    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""INSERT INTO retiros
            (user_id, username, monto, metodo, datos, estado, creado_en)
            VALUES (%s,%s,%s,%s,%s,'pendiente',%s) RETURNING id""",
            (user.id, user.username, Decimal(str(monto)),
             "manual", datos, datetime.now().isoformat()))
        rid = cur.fetchone()[0]

    fl(user.id)["paso"] = None
    await q.edit_message_text(
        f"⏳ <b>Retiro en revisión</b>\n\n"
        f"🆔 #{rid}\n💰 {monto:.2f} CUP\n📤 {esc(datos)}\n\n"
        f"Un admin lo procesará y te transferirá manualmente.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🏠", callback_data="menu:main")]]))

    if ADMIN_GROUP_ID:
        kb = InlineKeyboardMarkup([[
            InlineKeyboardButton("✅ Aprobar", callback_data=f"ret:ok:{rid}"),
            InlineKeyboardButton("❌ Rechazar", callback_data=f"ret:no:{rid}"),
        ]])
        caption = (
            f"💸 <b>RETIRO PENDIENTE</b>\n"
            f"━━━━━━━━━━━━━━━━━━━━\n"
            f"🆔 #{rid}\n"
            f"👤 {esc(user.username or user.first_name or 'usuario')} "
            f"(<code>{user.id}</code>)\n"
            f"💰 Monto: <b>{monto:.2f} CUP</b>\n"
            f"📤 Datos: {esc(datos)}\n"
            f"📅 {datetime.now().strftime('%d/%m/%Y %H:%M')}"
        )
        try:
            await context.bot.send_message(chat_id=ADMIN_GROUP_ID, text=caption,
                                            parse_mode="HTML", reply_markup=kb)
        except Exception as e:
            log(f"⚠️ admin grupo: {e}")


# ============================================================================
# ADMIN
# ============================================================================
async def admin_deposito_cb(update, context):
    q = update.callback_query
    await q.answer()
    if q.from_user.id != ADMIN_ID:
        await q.answer("Solo admin", show_alert=True)
        return
    _, accion, dep_id = q.data.split(":")
    dep_id = int(dep_id)

    if accion == "no":
        with get_conn() as conn:
            cur = conn.cursor()
            cur.execute("""UPDATE depositos SET estado='rechazado',
                admin_id=%s, admin_username=%s, resuelto_en=%s
                WHERE id=%s AND estado='pendiente' RETURNING user_id""",
                (q.from_user.id, q.from_user.username,
                 datetime.now().isoformat(), dep_id))
            row = cur.fetchone()
        if not row:
            await q.answer("Ya procesado", show_alert=True)
            return
        uid = row[0]
        try:
            await context.bot.send_message(chat_id=uid,
                text=f"❌ Depósito #{dep_id} rechazado.\n\nContacta a soporte.",
                parse_mode="HTML")
        except Exception:
            pass
        try:
            await q.edit_message_caption(caption=f"❌ Depósito #{dep_id} RECHAZADO", parse_mode="HTML")
        except Exception:
            try:
                await q.edit_message_text(f"❌ Depósito #{dep_id} RECHAZADO", parse_mode="HTML")
            except Exception:
                pass
        return

    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""SELECT user_id, monto FROM depositos
            WHERE id=%s AND estado='pendiente' FOR UPDATE""", (dep_id,))
        row = cur.fetchone()
    if not row:
        await q.answer("Ya procesado", show_alert=True)
        return
    uid, monto = row
    monto = float(monto)

    ok, nuevo_balance, err = aplicar_transaccion(uid, "deposito", monto,
                                                  referencia=f"deposito:{dep_id}")
    if not ok:
        await q.answer(f"Error: {err}", show_alert=True)
        return

    with get_conn() as conn:
        conn.cursor().execute("""UPDATE depositos SET estado='aprobado',
            admin_id=%s, admin_username=%s, resuelto_en=%s WHERE id=%s""",
            (q.from_user.id, q.from_user.username,
             datetime.now().isoformat(), dep_id))

    try:
        await context.bot.send_message(chat_id=uid,
            text=f"✅ <b>Depósito aprobado</b>\n\n"
                 f"🆔 #{dep_id}\n💰 +{monto:.2f} CUP\n"
                 f"💼 Saldo: <b>{float(nuevo_balance):.2f} CUP</b>\n\n"
                 f"¡Ya puedes apostar! ⚽",
            parse_mode="HTML")
    except Exception:
        pass

    try:
        await q.edit_message_caption(
            caption=f"✅ Depósito #{dep_id} APROBADO · {monto:.2f} CUP", parse_mode="HTML")
    except Exception:
        try:
            await q.edit_message_text(f"✅ Depósito #{dep_id} APROBADO · {monto:.2f} CUP", parse_mode="HTML")
        except Exception:
            pass


async def admin_retiro_cb(update, context):
    q = update.callback_query
    await q.answer()
    if q.from_user.id != ADMIN_ID:
        await q.answer("Solo admin", show_alert=True)
        return
    _, accion, rid = q.data.split(":")
    rid = int(rid)

    if accion == "no":
        with get_conn() as conn:
            cur = conn.cursor()
            cur.execute("""UPDATE retiros SET estado='rechazado',
                admin_id=%s, admin_username=%s, resuelto_en=%s
                WHERE id=%s AND estado='pendiente' RETURNING user_id""",
                (q.from_user.id, q.from_user.username,
                 datetime.now().isoformat(), rid))
            row = cur.fetchone()
        if not row:
            await q.answer("Ya procesado", show_alert=True)
            return
        uid = row[0]
        try:
            await context.bot.send_message(chat_id=uid,
                text=f"❌ Retiro #{rid} rechazado.\n\nContacta a soporte.",
                parse_mode="HTML")
        except Exception:
            pass
        try:
            await q.edit_message_text(f"❌ Retiro #{rid} RECHAZADO", parse_mode="HTML")
        except Exception:
            pass
        return

    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("""SELECT user_id, monto FROM retiros
            WHERE id=%s AND estado='pendiente' FOR UPDATE""", (rid,))
        row = cur.fetchone()
    if not row:
        await q.answer("Ya procesado", show_alert=True)
        return
    uid, monto = row
    monto = float(monto)

    ok, nuevo_balance, err = aplicar_transaccion(uid, "retiro", monto,
                                                  referencia=f"retiro:{rid}")
    if not ok:
        await q.answer(f"Error: {err}", show_alert=True)
        return

    with get_conn() as conn:
        conn.cursor().execute("""UPDATE retiros SET estado='aprobado',
            admin_id=%s, admin_username=%s, resuelto_en=%s WHERE id=%s""",
            (q.from_user.id, q.from_user.username,
             datetime.now().isoformat(), rid))

    try:
        await context.bot.send_message(chat_id=uid,
            text=f"✅ <b>Retiro aprobado</b>\n\n"
                 f"🆔 #{rid}\n💰 −{monto:.2f} CUP\n"
                 f"💼 Saldo: <b>{float(nuevo_balance):.2f} CUP</b>\n\n"
                 f"El admin te transferirá manualmente.",
            parse_mode="HTML")
    except Exception:
        pass

    try:
        await q.edit_message_text(f"✅ Retiro #{rid} APROBADO · {monto:.2f} CUP", parse_mode="HTML")
    except Exception:
        pass


# ============================================================================
# JOB LIQUIDACIÓN
# ============================================================================
async def job_liquidar_apuestas(context):
    log("🔍 Job liquidación")
    try:
        with get_conn() as conn:
            cur = conn.cursor()
            cur.execute("""SELECT id,user_id,match_id,mercado,seleccion,cuota,stake,
                local,visitante FROM apuestas_casa
                WHERE estado='pendiente' AND match_id IS NOT NULL LIMIT 100""")
            rows = cur.fetchall()
    except Exception as e:
        log(f"❌ job liquidar: {e}")
        return

    proc = 0
    for bid, uid, mid, mkt, sel, cuota, stake, loc, vis in rows:
        estado = await asyncio.to_thread(obtener_estado_partido, mid)
        if not estado or estado.get("status") != "FINISHED":
            continue
        fh, fa = estado.get("fh"), estado.get("fa")
        if fh is None or fa is None:
            continue

        try:
            ok = verificar_seleccion(mkt, sel, fh, fa)
        except Exception as e:
            log(f"⚠️ verificar {bid}: {e}")
            continue

        ganancia = Decimal(str(stake)) * Decimal(str(cuota))
        nuevo_estado = "ganada" if ok else "perdida"

        if ok:
            aplicar_transaccion(uid, "ganancia", float(ganancia),
                                referencia=f"apuesta:{bid}")

        with get_conn() as conn:
            conn.cursor().execute("""UPDATE apuestas_casa SET estado=%s,
                resultado_real=%s, verificado_en=%s WHERE id=%s""",
                (nuevo_estado, f"{fh}-{fa}", datetime.now().isoformat(), bid))

        try:
            if ok:
                await context.bot.send_message(chat_id=uid,
                    text=f"🎉 <b>¡GANASTE!</b>\n━━━━━━━━━━━━━━━━━━━━\n"
                         f"🏆 {esc(loc)} vs {esc(vis)}\n"
                         f"📊 Resultado: <b>{fh}-{fa}</b>\n\n"
                         f"🎯 {esc(mkt)} → {esc(sel)}\n"
                         f"💰 Ganancia: <b>+{float(ganancia):.2f} CUP</b>\n\n"
                         f"💼 Saldo actualizado.",
                    parse_mode="HTML")
            else:
                await context.bot.send_message(chat_id=uid,
                    text=f"😔 <b>Apuesta perdida</b>\n\n"
                         f"🏆 {esc(loc)} vs {esc(vis)}\n"
                         f"📊 Resultado: <b>{fh}-{fa}</b>\n\n"
                         f"Sigue intentándolo. ⚽",
                    parse_mode="HTML")
        except Exception:
            pass
        proc += 1
        await asyncio.sleep(0.3)
    log(f"✅ Job liquidación: {proc} procesadas")


# ============================================================================
# COMANDOS EXTRA
# ============================================================================
async def cmd_admin(update, context):
    if update.effective_user.id != ADMIN_ID:
        return
    with get_conn() as conn:
        cur = conn.cursor()
        cur.execute("SELECT COUNT(*), COALESCE(SUM(monto),0) FROM depositos WHERE estado='pendiente'")
        dep_pend = cur.fetchone()
        cur.execute("SELECT COUNT(*), COALESCE(SUM(monto),0) FROM retiros WHERE estado='pendiente'")
        ret_pend = cur.fetchone()
        cur.execute("SELECT COUNT(*) FROM apuestas_casa WHERE estado='pendiente'")
        bet_pend = cur.fetchone()[0]
        cur.execute("SELECT COALESCE(SUM(balance),0) FROM usuarios_casa")
        total_saldos = float(cur.fetchone()[0])
        cur.execute("SELECT COUNT(*) FROM usuarios_casa")
        users = cur.fetchone()[0]
    await update.message.reply_text(
        f"👑 <b>Panel Admin</b>\n━━━━━━━━━━━━━━━━━━━━\n"
        f"👥 Usuarios: {users}\n"
        f"💼 Saldos totales: <b>{total_saldos:.2f} CUP</b>\n\n"
        f"💰 Depósitos pendientes: {dep_pend[0]} ({float(dep_pend[1]):.2f} CUP)\n"
        f"💸 Retiros pendientes: {ret_pend[0]} ({float(ret_pend[1]):.2f} CUP)\n"
        f"🎯 Apuestas pendientes: {bet_pend}\n\n"
        f"<i>Los depósitos/retiros se aprueban desde el grupo admin.</i>",
        parse_mode="HTML")


async def cmd_whoami(update, context):
    u = update.effective_user
    get_o_crear_usuario(u.id, u.username, u.first_name)
    balance, bloqueado = get_balance(u.id)
    rol = "👑 Admin" if u.id == ADMIN_ID else "👤 Usuario"
    await update.message.reply_text(
        f"👤 <b>Tu info</b>\n\n🆔 {code(u.id)}\n📛 @{esc(u.username or 'N/A')}\n"
        f"🔑 {rol}\n💼 Saldo: <b>{float(balance):.2f} CUP</b>\n"
        f"🔒 Bloqueado: {'Sí' if bloqueado else 'No'}",
        parse_mode="HTML")


# ============================================================================
# /DIAGODDS
# ============================================================================
async def cmd_diagodds(update, context):
    if update.effective_user.id != ADMIN_ID:
        return
    await update.message.reply_text("🔍 Probando The Odds API...")

    BASE_URL = "https://api.the-odds-api.com/v4"
    LIGA = "soccer_italy_serie_a"
    key = ODDS_API_KEY

    tests = [
        ("A: solo apiKey", {"apiKey": key}),
        ("B: +regions=eu", {"apiKey": key, "regions": "eu"}),
        ("C: +markets=h2h", {"apiKey": key, "regions": "eu", "markets": "h2h"}),
        ("D: +bookmakers=pinnacle", {"apiKey": key, "regions": "eu", "markets": "h2h", "bookmakers": "pinnacle"}),
        ("E: +markets=h2h,totals", {"apiKey": key, "regions": "eu", "markets": "h2h,totals"}),
        ("F: sin regions", {"apiKey": key, "markets": "h2h"}),
    ]

    lineas = [f"🔑 KEY len: {len(key)}", ""]

    for nombre, params in tests:
        try:
            r = requests.get(f"{BASE_URL}/sports/{LIGA}/odds", params=params, timeout=20)
        except Exception as e:
            lineas.append(f"[{nombre}] RED ERROR: {e}")
            continue

        if r.status_code == 200:
            try:
                data = r.json()
                casas = ""
                if data:
                    casas = " · casas: " + str([b['key'] for b in data[0].get('bookmakers', [])][:8])
                lineas.append(f"[{nombre}] ✅ 200 · {len(data)} partidos{casas}")
            except Exception:
                lineas.append(f"[{nombre}] ✅ 200 · body: {r.text[:100]}")
        else:
            try:
                body = r.json()
            except Exception:
                body = r.text[:200]
            lineas.append(f"[{nombre}] ❌ {r.status_code} · {body}")

        await asyncio.sleep(0.3)

    texto = "\n".join(lineas)
    for i in range(0, len(texto), 4000):
        await update.message.reply_text(f"<pre>{esc(texto[i:i+4000])}</pre>", parse_mode="HTML")


# ============================================================================
# /DIAGMATCHES
# ============================================================================
async def cmd_diagmatches(update, context):
    if update.effective_user.id != ADMIN_ID:
        return
    await update.message.reply_text("🔍 Listando partidos con cuotas de Pinnacle...")

    BASE_URL = "https://api.the-odds-api.com/v4"
    ligas = {
        "soccer_spain_la_liga": "🇪🇸 La Liga",
        "soccer_epl": "🏴 Premier League",
        "soccer_italy_serie_a": "🇮🇹 Serie A",
        "soccer_germany_bundesliga": "🇩🇪 Bundesliga",
        "soccer_france_ligue_one": "🇫🇷 Ligue 1",
    }

    lineas = []
    for liga_key, liga_nombre in ligas.items():
        try:
            r = requests.get(
                f"{BASE_URL}/sports/{liga_key}/odds",
                params={
                    "apiKey": ODDS_API_KEY,
                    "regions": "eu",
                    "markets": "h2h",
                    "bookmakers": "pinnacle",
                    "oddsFormat": "decimal",
                },
                timeout=20,
            )
            if r.status_code != 200:
                lineas.append(f"\n{liga_nombre}: ❌ {r.status_code}")
                continue
            data = r.json()
            if not data:
                lineas.append(f"\n{liga_nombre}: (sin partidos con cuotas)")
                continue
            lineas.append(f"\n{liga_nombre}: {len(data)} partidos")
            for m in data[:5]:
                lineas.append(f"  · {m['home_team']} vs {m['away_team']}")
        except Exception as e:
            lineas.append(f"\n{liga_nombre}: ERROR {e}")
        await asyncio.sleep(0.3)

    texto = "\n".join(lineas) if lineas else "Sin datos"
    for i in range(0, len(texto), 4000):
        await update.message.reply_text(f"<pre>{esc(texto[i:i+4000])}</pre>", parse_mode="HTML")


# ============================================================================
# MAIN
# ============================================================================
def main():
    if not TELEGRAM_TOKEN:
        log("❌ Faltan tokens")
        return
    if not DATABASE_URL:
        log("❌ Falta DATABASE_URL")
        return
    if not ODDS_API_KEY:
        log("⚠️ Falta ODDS_API_KEY — sin Pinnacle, pero el modelo sigue funcionando")

    init_pool()
    init_db()
    init_llm()

    log(f"👑 Admin ID: {ADMIN_ID}")
    log(f"👥 Grupo admin ID: {ADMIN_GROUP_ID}")
    log(f"🔒 Beta cerrada: {'SÍ' if BETA_CERRADA else 'NO'} ({len(BETA_WHITELIST)} users)")
    log(f"🏦 The Odds API: {'ON' if ODDS_API_KEY else 'OFF'}")
    log(f"💵 Margen casa: {CASA_MARGEN*100:.0f}%")
    log(f"🎲 MonteCarlo: {N_SIMULACIONES} simulaciones · rho={RHO_DC}")

    app = Application.builder().token(TELEGRAM_TOKEN).build()

    app.add_handler(MessageHandler(filters.ALL, auth_middleware), group=-1)
    app.add_handler(CallbackQueryHandler(auth_middleware), group=-1)

    for cmd, fn in [("start", cmd_start), ("menu", cmd_menu),
                    ("terminos", cmd_terminos), ("whoami", cmd_whoami),
                    ("admin", cmd_admin), ("diagodds", cmd_diagodds),
                    ("diagmatches", cmd_diagmatches)]:
        app.add_handler(CommandHandler(cmd, fn))

    app.add_handler(CallbackQueryHandler(tyc_cb, pattern="^tyc:"))
    app.add_handler(CallbackQueryHandler(menu_main_cb, pattern="^menu:main$"))

    app.add_handler(CallbackQueryHandler(bet_paises_cb, pattern="^bet:paises$"))
    app.add_handler(CallbackQueryHandler(bet_pais_cb, pattern=r"^bet:pais:"))
    app.add_handler(CallbackQueryHandler(bet_liga_cb, pattern=r"^bet:liga:"))
    app.add_handler(CallbackQueryHandler(bet_match_cb, pattern=r"^bet:match:"))
    app.add_handler(CallbackQueryHandler(bet_mkt_cb, pattern=r"^bet:mkt:"))
    app.add_handler(CallbackQueryHandler(bet_sel_cb, pattern=r"^bet:sel:"))

    app.add_handler(CallbackQueryHandler(money_main_cb, pattern="^money:main$"))
    app.add_handler(CallbackQueryHandler(money_dep_cb, pattern="^money:dep$"))
    app.add_handler(CallbackQueryHandler(money_wit_cb, pattern="^money:wit$"))
    app.add_handler(CallbackQueryHandler(money_hist_cb, pattern="^money:hist$"))
    app.add_handler(CallbackQueryHandler(retiro_confirmar_cb, pattern="^retiro:confirmar$"))

    app.add_handler(CallbackQueryHandler(bets_list_cb, pattern="^bets:list$"))
    app.add_handler(CallbackQueryHandler(help_ai_cb, pattern="^help:ai$"))

    app.add_handler(CallbackQueryHandler(admin_deposito_cb, pattern=r"^dep:(ok|no):"))
    app.add_handler(CallbackQueryHandler(admin_retiro_cb, pattern=r"^ret:(ok|no):"))

    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, flow_text_handler), group=1)
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, responder_consulta), group=2)
    app.add_handler(MessageHandler(filters.PHOTO, photo_handler))

    if app.job_queue:
        app.job_queue.run_repeating(job_liquidar_apuestas,
                                     interval=VERIFICAR_INTERVALO_MIN * 60, first=30)

    log("🤖 MaxStats Casa de Apuestas corriendo")
    app.run_polling()


if __name__ == "__main__":
    main()
