"""E117: prosta arytmetyka przedzialowa na tablicach numpy.
Dzialania +, -, *, / sa w IEEE poprawnie zaokraglane (do najblizszej), wiec wynik poszerzony o 1 ulp na zewnatrz
(np.nextafter) zawiera wartosc dokladna. Funkcje exp, log, log1p, expm1 poszerzam wzglednie o REL = 1e-12 (+ TINY):
zakladam tylko, ze biblioteka liczy je z bledem wzglednym < 1e-12 (deklarowane bledy to kilka ulp, ok. 1e-15).
Sumy: oszacowanie Highama |fl(sum) - sum| <= gamma_n sum |x_i|, gamma_n = n u/(1 - n u).
Ein(y) = sum_{n>=1} y^n/(n n!) liczone szeregiem tylko z +, *, / i jawna reszta (bez bibliotecznych funkcji)."""
import math
import numpy as np

U = 2.0 ** -53
REL = 1e-12
TINY = 1e-300
INF = np.inf

def dn(x): return np.nextafter(np.asarray(x, float), -INF)
def up(x): return np.nextafter(np.asarray(x, float), INF)
def gam(n): return n * U / (1 - n * U)

def _fix(lo, hi):
    lo = np.asarray(lo, float); hi = np.asarray(hi, float)
    return np.where(np.isnan(lo), -INF, lo), np.where(np.isnan(hi), INF, hi)

class IV:
    __array_priority__ = 1000
    def __init__(self, lo, hi=None):
        lo = np.asarray(lo, float)
        hi = lo if hi is None else np.asarray(hi, float)
        self.lo, self.hi = _fix(lo, hi)
    def __add__(s, o):
        o = iv(o)
        with np.errstate(invalid="ignore", over="ignore"): return IV(dn(s.lo + o.lo), up(s.hi + o.hi))
    __radd__ = __add__
    def __neg__(s): return IV(-s.hi, -s.lo)
    def __sub__(s, o):
        o = iv(o)
        with np.errstate(invalid="ignore", over="ignore"): return IV(dn(s.lo - o.hi), up(s.hi - o.lo))
    def __rsub__(s, o): return iv(o) - s
    def __mul__(s, o):
        o = iv(o)
        with np.errstate(invalid="ignore", over="ignore"):
            c = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        lo = np.minimum.reduce([np.where(np.isnan(x), -INF, x) for x in c])
        hi = np.maximum.reduce([np.where(np.isnan(x), INF, x) for x in c])
        return IV(dn(lo), up(hi))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = iv(o)
        if not np.all(o.lo > 0): raise ValueError("dzielnik musi byc dodatni")
        with np.errstate(invalid="ignore", over="ignore", divide="ignore"):
            c = [s.lo / o.lo, s.lo / o.hi, s.hi / o.lo, s.hi / o.hi]
        lo = np.minimum.reduce([np.where(np.isnan(x), -INF, x) for x in c])
        hi = np.maximum.reduce([np.where(np.isnan(x), INF, x) for x in c])
        return IV(dn(lo), up(hi))
    def __rtruediv__(s, o): return iv(o) / s
    def __getitem__(s, k): return IV(s.lo[k], s.hi[k])
    @property
    def shape(s): return s.lo.shape
    def __repr__(s): return "IV(%s, %s)" % (s.lo, s.hi)

def iv(x):
    return x if isinstance(x, IV) else IV(x, x)

def from_float(v):
    """Wynik jednej poprawnie zaokraglonej operacji: wartosc dokladna lezy w [dn(v), up(v)]."""
    return IV(dn(v), up(v))

def _wlo(v):
    v = np.asarray(v, float)
    with np.errstate(invalid="ignore", over="ignore"):
        w = dn(v - np.abs(v) * REL - TINY)
    return np.where(np.isinf(v), v, w)

def _whi(v):
    v = np.asarray(v, float)
    with np.errstate(invalid="ignore", over="ignore"):
        w = up(v + np.abs(v) * REL + TINY)
    return np.where(np.isinf(v), v, w)

def iexp(a):
    a = iv(a)
    with np.errstate(over="ignore"):
        return IV(np.maximum(_wlo(np.exp(a.lo)), 0.0), _whi(np.exp(a.hi)))

def ilog(a):
    a = iv(a)
    with np.errstate(divide="ignore", invalid="ignore"):
        lo = np.where(a.lo > 0, _wlo(np.log(np.maximum(a.lo, 1e-320))), -INF)
        hi = np.where(a.hi > 0, _whi(np.log(np.maximum(a.hi, 1e-320))), -INF)
    return IV(lo, hi)

def ilog1p(a):
    a = iv(a)
    with np.errstate(divide="ignore", invalid="ignore"):
        lo = np.where(a.lo > -1, _wlo(np.log1p(np.maximum(a.lo, -1 + 1e-16))), -INF)
        hi = np.where(a.hi > -1, _whi(np.log1p(np.maximum(a.hi, -1 + 1e-16))), -INF)
    return IV(lo, hi)

def iexpm1(a):
    a = iv(a)
    with np.errstate(over="ignore"):
        return IV(np.maximum(_wlo(np.expm1(a.lo)), -1.0), _whi(np.expm1(a.hi)))

def imin(a, axis=0): return IV(np.min(a.lo, axis=axis), np.min(a.hi, axis=axis))
def imax(a, axis=0): return IV(np.max(a.lo, axis=axis), np.max(a.hi, axis=axis))
def imaximum(a, b):
    a, b = iv(a), iv(b); return IV(np.maximum(a.lo, b.lo), np.maximum(a.hi, b.hi))
def iminimum(a, b):
    a, b = iv(a), iv(b); return IV(np.minimum(a.lo, b.lo), np.minimum(a.hi, b.hi))
def where(c, a, b):
    a, b = iv(a), iv(b); return IV(np.where(c, a.lo, b.lo), np.where(c, a.hi, b.hi))

def isum(a, axis=None):
    """Suma z oszacowaniem Highama (dowolne znaki)."""
    a = iv(a)
    n = a.lo.size if axis is None else a.lo.shape[axis]
    g = 2 * gam(max(n, 1))
    with np.errstate(invalid="ignore", over="ignore"):
        sl = np.sum(a.lo, axis=axis); sh = np.sum(a.hi, axis=axis)
        al = np.sum(np.abs(a.lo), axis=axis); ah = np.sum(np.abs(a.hi), axis=axis)
    return IV(dn(sl - g * al), up(sh + g * ah))

def icumsum(a, axis=-1, prepend_zero=True):
    """Sumy czesciowe (rekurencyjnie, jak np.cumsum) z oszacowaniem Highama; z zerem na poczatku."""
    a = iv(a)
    n = a.lo.shape[axis]
    g = 2 * gam(max(n, 1))
    with np.errstate(invalid="ignore", over="ignore"):
        cl = np.cumsum(a.lo, axis=axis); ch = np.cumsum(a.hi, axis=axis)
        al = np.cumsum(np.abs(a.lo), axis=axis); ah = np.cumsum(np.abs(a.hi), axis=axis)
    lo = dn(cl - g * al); hi = up(ch + g * ah)
    if prepend_zero:
        z = np.zeros_like(np.take(lo, [0], axis=axis))
        lo = np.concatenate([z, lo], axis=axis); hi = np.concatenate([z, hi], axis=axis)
    return IV(lo, hi)

def ilogsumexp_hi(x_hi):
    """Gorne oszacowanie ln sum exp(x_i) dla gornych oszacowan x_i."""
    x = np.asarray(x_hi, float)
    m = float(np.max(x))
    if not np.isfinite(m): return m
    e = iexp(IV(x - m, up(x - m)))       # x - m <= 0; up() bo odejmowanie zaokraglone
    s = isum(e)
    return float(up(m + ilog(s).hi))

# --- Ein i Ei ---
GAMMA = IV(0.5772156649015328, 0.5772156649015329)   # gamma = 0.57721566490153286...

def _ein_series(y):
    """Dolne i gorne oszacowanie Ein(y) dla dokladnych y w [0, 700]."""
    y = np.asarray(y, float)
    shp = y.shape; yf = y.ravel()
    order = np.argsort(yf); ys = yf[order]
    N = np.ceil(2 * ys + 30).astype(np.int64)
    Nmax = int(N[-1]) if len(N) else 0
    t = np.ones_like(ys); s = np.zeros_like(ys)
    for n in range(1, Nmax + 1):
        k0 = int(np.searchsorted(N, n, side="left"))
        if k0 >= len(ys): break
        t[k0:] = t[k0:] * ys[k0:] / n
        s[k0:] = s[k0:] + t[k0:] / n
    # t = y^N/N! (z bledem wzgl. <= gamma_{2N}); reszta: sum_{n>N} y^n/(n n!) <= 2 t y/(N+1)^2, bo y/(N+2) <= 1/2
    rel = gam(4 * N + 8)
    R = 2 * t * (1 + rel) * ys / (N + 1.0) ** 2
    lo = dn(s * (1 - rel)); hi = up((s + R) * (1 + 2 * rel))
    out_lo = np.empty_like(yf); out_hi = np.empty_like(yf)
    out_lo[order] = lo; out_hi[order] = hi
    return out_lo.reshape(shp), out_hi.reshape(shp)

def iein(a):
    """Ein na przedziale (Ein rosnaca, Ein(y) = sum y^n/(n n!) dla y >= 0); argumenty > 700 daja +inf u gory."""
    a = iv(a)
    if np.any(a.lo < 0): raise ValueError("Ein tylko dla y >= 0")
    lo_arg = np.minimum(a.lo, 700.0); hi_arg = np.minimum(a.hi, 700.0)
    lo, _ = _ein_series(lo_arg)
    _, hi = _ein_series(hi_arg)
    hi = np.where(a.hi > 700, INF, hi)
    return IV(lo, hi)

def iei(a):
    """Ei(x) = gamma + ln x + Ein(x) dla x > 0."""
    a = iv(a)
    return GAMMA + ilog(a) + iein(a)
