# odds.py
"""
Cliente The Odds API para la casa de apuestas MaxStats.
- Casa ancla: Pinnacle (sharp bookmaker).
- Fallback: mejor casa disponible.
- Margen de la casa: configurable (CASA_MARGEN, default 5%).
- Caché: 30 min en Postgres (inyectada desde main.py).
"""
import os, time, requests
from datetime import datetime
import unicodedata

# ============================================================================
# CONFIG
# ============================================================================
ODDS_API_KEY = os.getenv("ODDS_API_KEY", "")
ODDS_BASE = "https://api.the-odds-api.com/v4"

CASA_MARGEN = float(os.getenv("CASA_MARGEN", "0.05"))

# Orden de preferencia de casas ancla
CASAS_PREFERIDAS = ["pinnacle", "betfair_ex_eu", "onexbet", "williamhill", "bet365"]

# Mapeo Football-Data → The Odds API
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

MERCADOS_API = "h2h,totals,btts"
TTL_CUOTAS = 1800  # 30 min


# ============================================================================
# NORMALIZACIÓN DE NOMBRES
# ============================================================================
def _strip_accents(s):
    return ''.join(c for c in unicodedata.normalize('NFD', s)
                   if unicodedata.category(c) != 'Mn')


ALIASES = {
    'man utd': 'manchester united', 'man united': 'manchester united',
    'manchester utd': 'manchester united', 'man city': 'manchester city',
    'newcastle': 'newcastle united', 'newcastle utd': 'newcastle united',
    'spurs': 'tottenham hotspur', 'tottenham': 'tottenham hotspur',
    'wolves': 'wolverhampton', 'west ham': 'west ham united',
    'brighton': 'brighton hove albion',
    'nottingham': 'nottingham forest', 'nottm forest': 'nottingham forest',
    'barca': 'barcelona', 'barça': 'barcelona',
    'atletico': 'atletico madrid', 'atleti': 'atletico madrid',
    'betis': 'real betis', 'athletic': 'athletic bilbao', 'sociedad': 'real sociedad',
    'inter': 'inter milan', 'internazionale': 'inter milan', 'inter de milan': 'inter milan',
    'milan': 'ac milan', 'juve': 'juventus',
    'bayern': 'bayern munich', 'bayern munchen': 'bayern munich',
    'dortmund': 'borussia dortmund', 'bvb': 'borussia dortmund',
    'leverkusen': 'bayer leverkusen',
    'gladbach': 'borussia monchengladbach', 'monchengladbach': 'borussia monchengladbach',
    'frankfurt': 'eintracht frankfurt', 'wolfsburg': 'vfl wolfsburg', 'stuttgart': 'vfb stuttgart',
    'psg': 'paris saint germain', 'paris sg': 'paris saint germain',
    'marseille': 'olympique marseille', 'om': 'olympique marseille',
    'lyon': 'olympique lyonnais', 'ol': 'olympique lyonnais', 'monaco': 'as monaco',
    'sporting': 'sporting cp', 'sporting lisboa': 'sporting cp',
    'porto': 'fc porto', 'benfica': 'sl benfica', 'braga': 'sc braga',
    'psv': 'psv eindhoven',
}


def _normalizar_nombre(s):
    if not s: return ""
    s = _strip_accents(s).lower().strip()
    for ch in ['.', ',', "'", '’', '·', '/']:
        s = s.replace(ch, ' ')
    s = ' '.join(s.split())
    for prefix in ['fc ', 'cf ', 'sc ', 'as ', 'ac ', 'ss ', 'ssc ',
                   'ud ', 'cd ', 'rc ', 'rcd ']:
        if s.startswith(prefix):
            s = s[len(prefix):]; break
    for suffix in [' fc', ' cf', ' sc', ' afc', ' ac', ' fk', ' bk']:
        if s.endswith(suffix):
            s = s[:-len(suffix)]; break
    s = s.strip()
    if s in ALIASES: s = ALIASES[s]
    return s


def _nombres_coinciden(a, b):
    """Match estricto. Ante la duda, False (mejor perder un partido que inventar cuotas)."""
    if not a or not b: return False
    if a == b: return True
    if len(a) >= 4 and a in b: return True
    if len(b) >= 4 and b in a: return True
    wa, wb = a.split(), b.split()
    if len(wa) >= 2 and len(wb) >= 2 and wa[0] == wb[0] and wa[-1] == wb[-1]:
        return True
    return False


# ============================================================================
# MARGEN DE LA CASA
# ============================================================================
def cuota_con_margen(cuota_ancla, margen=CASA_MARGEN):
    """Aplica margen de la casa sobre la cuota del ancla.
    cuota_casa = cuota_ancla * (1 - margen)
    """
    if not cuota_ancla or cuota_ancla <= 1:
        return None
    return round(cuota_ancla * (1 - margen), 2)


# ============================================================================
# SELECCIÓN DE CASA Y EXTRACCIÓN DE CUOTAS
# ============================================================================
def _elegir_casa(bookmakers):
    """Elige la casa ancla según CASAS_PREFERIDAS.
    Devuelve (nombre_key, bookmaker_dict) o (None, None).
    """
    if not bookmakers:
        return None, None
    por_key = {bm.get("key"): bm for bm in bookmakers}
    for pref in CASAS_PREFERIDAS:
        if pref in por_key:
            return pref, por_key[pref]
    for bm in bookmakers:
        if any(m.get("key") == "h2h" for m in bm.get("markets", [])):
            return bm.get("key"), bm
    return None, None


def _extraer_cuotas(casa_bm, home_norm, away_norm):
    """Extrae cuotas de un bookmaker.
    Devuelve dict con 1, X, 2, over/under 1.5/2.5/3.5, btts_si/no.
    """
    out = {}
    if not casa_bm: return out

    for market in casa_bm.get("markets", []):
        key = market.get("key")

        if key == "h2h":
            for o in market.get("outcomes", []):
                name_norm = _normalizar_nombre(o.get("name", ""))
                price = o.get("price")
                if not price: continue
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
                if not price or point is None: continue
                if point == 1.5:
                    if "over" in name: out["over_15"] = price
                    elif "under" in name: out["under_15"] = price
                elif point == 2.5:
                    if "over" in name: out["over_25"] = price
                    elif "under" in name: out["under_25"] = price
                elif point == 3.5:
                    if "over" in name: out["over_35"] = price
                    elif "under" in name: out["under_35"] = price

        elif key == "btts":
            for o in market.get("outcomes", []):
                name = (o.get("name") or "").lower()
                price = o.get("price")
                if not price: continue
                if name in ("yes", "si", "sí"): out["btts_si"] = price
                elif name in ("no",): out["btts_no"] = price

    return out


# ============================================================================
# API PRINCIPAL
# ============================================================================
def obtener_cuotas(liga_fd, equipo_local, equipo_visitante, cache_get, cache_set):
    """
    Obtiene cuotas de The Odds API para un partido.
    Devuelve:
      {
        "casa_ancla": "pinnacle",
        "cuotas": {"1": 2.10, "X": 3.40, "2": 3.50, "over_25": 1.95, ...},
        "cuotas_raw": {...}  # sin margen, para auditoría
      }
    o None.
    """
    if not ODDS_API_KEY:
        return None

    liga_odds = LIGAS_ODDS.get(liga_fd)
    if not liga_odds:
        return None

    home_norm = _normalizar_nombre(equipo_local)
    away_norm = _normalizar_nombre(equipo_visitante)
    if not home_norm or not away_norm:
        return None

    cache_key = f"odds_{liga_odds}_{home_norm}_{away_norm}"
    cached = cache_get(cache_key, TTL_CUOTAS)
    if cached is not None:
        return cached

    try:
        url = f"{ODDS_BASE}/sports/{liga_odds}/odds"
        params = {
            "apiKey": ODDS_API_KEY,
            "regions": "eu,uk",
            "markets": MERCADOS_API,
            "oddsFormat": "decimal",
        }
        r = requests.get(url, params=params, timeout=20)

        if r.status_code == 401:
            print("⚠️ Odds API: key inválida"); return None
        if r.status_code == 429:
            print("⚠️ Odds API: rate limit"); return None
        if r.status_code != 200:
            print(f"⚠️ Odds API {r.status_code}"); return None

        data = r.json()

        for match in data:
            api_home = _normalizar_nombre(match.get("home_team", ""))
            api_away = _normalizar_nombre(match.get("away_team", ""))
            if not _nombres_coinciden(home_norm, api_home): continue
            if not _nombres_coinciden(away_norm, api_away): continue

            casa_key, casa_bm = _elegir_casa(match.get("bookmakers", []))
            if not casa_bm:
                continue

            cuotas_raw = _extraer_cuotas(casa_bm, home_norm, away_norm)
            if not cuotas_raw:
                continue

            cuotas_finales = {}
            for k, v in cuotas_raw.items():
                c = cuota_con_margen(v)
                if c:
                    cuotas_finales[k] = c

            if not cuotas_finales:
                continue

            result = {
                "casa_ancla": casa_key,
                "cuotas": cuotas_finales,
                "cuotas_raw": cuotas_raw,
            }
            cache_set(cache_key, result)
            print(f"💰 Cuotas {casa_key}: {equipo_local} vs {equipo_visitante}")
            return result

        print(f"📭 Sin cuotas: {equipo_local} vs {equipo_visitante}")
        return None
    except Exception as e:
        print(f"⚠️ Odds API: {e}")
        return None
