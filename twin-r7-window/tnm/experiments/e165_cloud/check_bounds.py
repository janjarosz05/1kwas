"""E165: kontrola liczbowa dwoch poprawionych oszacowan na prawdziwych liczbach pierwszych do 1e8 (float64, to nie dowod):
(1) sum_{a < q <= b} 1/q <= ln(ln b/ln a) + 0,4/ln^3 a + 0,1 (1 + 1/ln a)(1 - (ln a/ln b)^2)/ln^2 a dla a >= 1e7;
(2) sum_{1e7 < q <= x} (2/q)(q^sigma - 1) <= 2 (Ein(sigma ln x) - Ein(sigma ln 1e7)) + expm1(sigma ln x)(1,3334/ln^3 Q0 + 0,2/ln^2 Q0).
Wypisuje najmniejszy zapas (prawa strona minus lewa)."""
import json, math, sys
import numpy as np
from scipy.special import expi
N = 10 ** 8
s = np.ones(N + 1, bool); s[:2] = False
for i in range(2, int(N ** 0.5) + 1):
    if s[i]: s[i * i::i] = False
q = np.nonzero(s)[0].astype(float); q = q[q > 1e7]
lq = np.log(q); inv = np.cumsum(1 / q)
LQ0 = math.log(1e7)
def Ein(y): return expi(y) - np.log(y) - np.euler_gamma
out = {"cells": [], "chernoff": []}
for r in (1.005, 1.05):
    la = LQ0; worst = None
    while la * r <= math.log(N):
        lb = la * r
        i0 = np.searchsorted(lq, la, side="right"); i1 = np.searchsorted(lq, lb, side="right")
        lhs = inv[i1 - 1] - (inv[i0 - 1] if i0 > 0 else 0.0)
        rhs = math.log(lb / la) + 0.4 / la ** 3 + 0.1 * (1 + 1 / la) * (1 - (la / lb) ** 2) / la ** 2
        rhs_old = math.log(lb / la) + 0.2 / la ** 3 + 0.2 / lb ** 3 + 0.1 * (1 + 1 / la) * (1 / la ** 2 - 1 / lb ** 2)
        if worst is None or rhs - lhs < worst[0]: worst = (rhs - lhs, la, lhs, rhs, rhs_old - lhs)
        la = lb
    out["cells"].append({"ratio": r, "min_margin": worst[0], "at_ln_a": worst[1], "sum": worst[2], "bound": worst[3]})
for U in (math.log(2e7), math.log(5e7), math.log(1e8)):
    for y in (0.5, 1.0, 2.0):
        sg = y / U; m = lq <= U
        lhs = float(np.sum((2 / q[m]) * np.expm1(sg * lq[m])))
        rhs = 2 * (Ein(y) - Ein(sg * LQ0)) + math.expm1(y) * (1.3334 / LQ0 ** 3 + 0.2 / LQ0 ** 2)
        out["chernoff"].append({"ln_x": U, "c_tau": y, "sum": lhs, "bound": rhs, "margin": rhs - lhs})
out["min_margin_cells"] = min(c["min_margin"] for c in out["cells"]); out["min_margin_chernoff"] = min(c["margin"] for c in out["chernoff"])
json.dump(out, open(sys.argv[1], "w"), indent=1)
print(json.dumps(out, indent=1))
