"""E116 Q2: granica ciagla (m -> infinity) metody z E114 (Legendre + Buchstab, gorne sito Selberga z G ograniczonym
metoda Rankina, sigma = c/ln p). Zmienna t = ln p/ln z, s = ln D/ln z = theta (k+1)/2 (D = X^theta, X ~ sqrt(m)/8,
z = (2m)^(1/(k+1))), u(t) = ln xi_p/ln p = (s/t - 1)/2.
Rankin w granicy: G V(p) >= R(u) = 1 - min_c exp(2 J(c) - c u), J(c) = int_0^1 (e^(cv) - 1)/v dv.
Buchstab: Sum (2/p) V(p) = V(z1) - V(z) dokladnie, wiec
  val_inf(s) = 1 - int_0^1 2 t^(-3) (1/R(u(t)) - 1) dt   (potrzeba R(u(1)) > 0, czyli u(1) > 2).
Reszta Selberga i blad Legendre'a znikaja w granicy (X^(theta-1) -> 0)."""
import json, math, sys
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad

def J(c):
    if c < 30:
        s, term, n = 0.0, 1.0, 0
        while True:
            n += 1; term *= c / n; add = term / n; s += add
            if add < 1e-17 * s: return s
    return quad(lambda v: math.expm1(c * v) / v, 0, 1, limit=200)[0]

def logtail(u):
    """min_c (2 J(c) - c u): punkt krytyczny 2 (e^c - 1)/c = u."""
    if u <= 2: return 0.0
    c = brentq(lambda c: 2 * math.expm1(c) / c - u, 1e-9, 200)
    return 2 * J(c) - c * u

def R(u):
    return 1 - math.exp(logtail(u)) if u > 2 else 0.0

def val_inf(s):
    if (s - 1) / 2 <= 2: return -math.inf
    f = lambda t: 2 * t ** -3 * (1 / R((s / t - 1) / 2) - 1)
    return 1 - quad(f, 1e-6, 1, limit=400, points=[0.5, 0.8, 0.9, 0.95])[0]

if __name__ == "__main__":
    out = {"note": __doc__, "rows": []}
    for k in (12, 13, 14, 15, 16, 18, 20):
        best = None
        for th in np.arange(0.60, 0.9501, 0.01):
            s = th * (k + 1) / 2
            v = val_inf(s)
            if best is None or v > best[1]: best = (round(float(th), 2), v, s)
        th1 = 0.95; v95 = val_inf(th1 * (k + 1) / 2)
        out["rows"].append({"k": k, "best_theta_le_0.95": best[0], "s": best[2], "val_inf": best[1], "val_inf_theta_0.95": v95})
        print(k, best, v95, flush=True)
    # s_0 metody Rankina: najmniejsze s z val_inf > 0
    s0 = brentq(lambda s: val_inf(s) if val_inf(s) > -1e9 else -1e9, 5.05, 12)
    out["s0_rankin"] = s0
    print("s0 Rankina", s0)
    json.dump(out, open(sys.argv[1], "w"), indent=1)
