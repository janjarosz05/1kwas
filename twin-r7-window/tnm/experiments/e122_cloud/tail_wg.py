"""E122 (D11): ogon sita wazonego (tail_w.py z E119) z dokladnym G w gornym oszacowaniu (jak tail_g.py z E121).
Dla p = z^t, z <= p < y: G_z(xi_p) V(z) = P(sum_{q<z} B_q ln q / ln z < (theta2 rho - t)/2) >= max(1 - T (Rankin, lnT_z),
max_u (1 - P(A >= u)) P(C_1 < (theta2 rho - t)/2 - u)), A = czesc q < z^tb (Chernoff, sup po ln z >= L*), C_1 = czesc
z^tb <= q < z dominowana zlozonym Poissonem po komorkach w t (tail_g.build_C, lambda z Dusartem przy L*).
rho = ln X/ln z rosnie z m, wiec wartosc przy m* daje oszacowanie dla wszystkich m >= m*. Reszty, E2 i dolne S jak E119.
Uzycie: tail_wg.py r h a log10m* wynik.json"""
import json, math, sys
import numpy as np
ARGV = list(sys.argv); sys.argv = ["x"]
sys.path.insert(0, "/home/user/mmm/tnm/experiments/e119_cloud"); sys.path.insert(0, "/home/user/mmm/tnm/experiments/e121_cloud")
import tail_w as TW
import tail_g as TGm
TR = TW.TR
from explicit_rig import LQ0, LN2, LN8, EXR, ETA, lnV, nq, Q0

def gv_w(L, tau, cdfs, NBt, Fc):
    if L <= 0: return 0.0
    i = len(tau) - 1
    us = np.linspace(0, L, 401)[1:]
    pA = 1 - np.min(np.exp(np.minimum(-TGm.CC[:, None] * us[None, :] + Fc[:, None], 0.0)), axis=0)
    k = np.ceil((L - us) / TGm.HT - 1e-12).astype(np.int64) - 1
    k = np.minimum(k, NBt - 1)
    pC = np.where(k < 0, 0.0, np.maximum(cdfs[i][np.maximum(k, 0)], 0.0))
    return float(np.max(np.maximum(pA, 0.0) * pC))

def U_tail_g(a, h, R, theta2, Lstar, ratio=1.002):
    # reszty, E2 i warunki monotonicznosci z TW.U_tail (nie zaleza od T); T podmienione na stale ujemne, zeby U_tail nie
    # konczyl sie wczesniej na T >= 1 (jego U jest wtedy bez znaczenia i nie jest uzywane)
    orig = TW.lnT_z
    TW.lnT_z = lambda c, t, thrho, Ls: np.full(np.shape(c), -50.0)
    try:
        base = TW.U_tail(a, h, R, theta2, Lstar, ratio)
    finally:
        TW.lnT_z = orig
    if "rho" not in base: return base
    rho, thrho, ty = base["rho"], base["thrho"], base["ty"]
    tb = LQ0 / Lstar
    Fc = np.array([TGm.chernoff_F(c, tb, Lstar) for c in TGm.CC])
    tau, cdfs, NBt = TGm.build_C(Lstar, tb, thrho / 2 + 0.01)
    n = int(math.ceil(math.log(ty) / math.log(ratio)))
    t = ratio ** np.arange(n + 1); t[-1] = ty; t = np.minimum(t, ty)
    U = 0.0; used = 0
    for j in range(n):
        lnT = float(np.min(TW.lnT_z(TR.CG, t[j + 1], thrho, Lstar)))
        gT = -math.expm1(lnT) if lnT < 0 else 0.0
        gD = gv_w((thrho - t[j + 1]) / 2, tau, cdfs, NBt, Fc)
        g = max(gT, gD)
        if gD > gT: used += 1
        if g <= 0: return {"U": math.inf, "why": "brak G przy t = %.3f" % t[j + 1]}
        w = 2 / g
        La, Lb = t[j] * Lstar, t[j + 1] * Lstar
        dl = math.log(t[j + 1] / t[j])
        e = 0.2 / La ** 3 + 0.2 / Lb ** 3 + 0.2 * (1 + 1 / La) * dl / La ** 2
        U += w * (dl + e)
    out = dict(base); out.update(U=U, cells_dp_better=used, cells=n)
    return out

def tail_wg(r, h, a, log10m, theta1s=(0.85, 0.9, 0.95), theta2s=(0.8, 0.85, 0.9, 0.95)):
    Lstar = TR.Lstar_of(a - 1, log10m)
    R = r - h
    best_low = None
    for th1 in theta1s:
        lo = TR.tail(a - 1, th1, Lstar)
        if lo.get("ok"):
            v = lo["val"]
            if best_low is None or v > best_low[0]: best_low = (v, th1)
    if best_low is None: return {"ok": False, "why": "dolne oszacowanie nie przechodzi"}
    best = None
    for th2 in theta2s:
        u = U_tail_g(a, h, R, th2, Lstar)
        if not math.isfinite(u["U"]): continue
        if not all(u["mono"].values()): continue
        W = best_low[0] - (u["U"] + u["rem"] + u["E2"]) / (h + 1)
        if best is None or W > best["W"]:
            best = {"W": W, "S_low": best_low[0], "theta1": best_low[1], "theta2": th2, **u}
    if best is None: return {"ok": False, "why": "gorne oszacowanie nie przechodzi"}
    best.update(ok=bool(best["W"] > 0), r=r, h=h, a=a, log10m_star=log10m, Lstar=Lstar)
    return best

if __name__ == "__main__":
    r, h, a, lm = int(ARGV[1]), int(ARGV[2]), int(ARGV[3]), float(ARGV[4])
    res = tail_wg(r, h, a, lm)
    print(json.dumps(res, indent=1, default=float))
    if len(ARGV) > 5: json.dump(res, open(ARGV[5], "w"), indent=1, default=float)
