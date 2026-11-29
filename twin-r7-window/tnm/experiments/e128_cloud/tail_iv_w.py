"""E128 (D15): ogon sita wazonego z E122 (tail_wg.py) w arytmetyce przedzialowej E117.
Jedno oszacowanie dla wszystkich m >= m*, z = (2m)^(1/a), y = z^(t_y):
  W/(X V(z)) >= S_dol - [U + reszty + E2]/(h + 1).
S_dol: tail_iv_g.tail(a - 1, theta1, log10m*) z E124 (lemat ogona w przedzialach, dokladne G, MARG = 1e-8).
U = sum po komorkach t w [1, t_y] z (2/g) (ln(t_b/t_a) + bledy sumy 1/p), g = dolne oszacowanie G_z(xi_p) V(z) =
  P(sum_{q<z} B_q ln q/ln z < (theta2 rho - t)/2) z tail_g.gv_dp (Chernoff dla q < 1e7 z F_c w gore jak w E124, zlozony Poisson
  dla reszty, dystrybuanty minus 1e-9) minus MARG; do gv_dp ide z theta2 rho* zaokraglonym w dol i pomniejszonym o 1e-9
  (2,5e-6 przedzialu siatki HT, a bledy zaokraglen indeksu sa rzedu 1e-11), bo indeks komorki rozkladu to skok.
  Oszacowanie Rankina (lnT_z) pomijam: w E122 rozklad byl lepszy we wszystkich 1163 komorkach.
Reszty, E2 i warunki monotonicznosci jak w tail_w.py (E119), kazda wielkosc w IV; na koncu dolne oszacowanie W.
Uzycie: tail_iv_w.py r h a log10m* wynik.json"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e124_cloud")); sys.path.insert(0, os.path.join(HERE, "..", "e117_cloud"))
sys.path.insert(0, os.path.join(HERE, "..", "e121_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import tail_iv_g as TI
sys.argv = _A
from iv import IV, iexp, ilog, ilog1p, iexpm1, isum, dn, up, INF
R, TGm = TI.R, TI.TGm
LQ0, ETA, K, LN2, LN8, LN10 = R.LQ0, R.ETA, R.K, R.LN2, R.LN8, R.LN10
MARG = TI.MARG
LQ0f = TI.LQ0f

def U_tail_iv(a, h, Rr, theta2, Lstar, ratio=1.002):
    ell = IV(float(a)) * IV(Lstar) - LN2
    rho = IV(float(a)) * (IV(0.5) * ell - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * ell))) / (LN2 + ell)
    thrho = IV(theta2) * rho
    rho_lo, thrho_lo = float(rho.lo), float(thrho.lo)
    ty = (2 * a - h) / (Rr + 1) * (1 + 1e-9) + 1e-6                     # dokladna liczba float
    rule_ok = float((IV(float(2 * a - h)) / IV(ty)).hi) < Rr + 1         # (2a - h)/t_y < R + 1: Omega(n(n+2)) <= r
    if not rule_ok: return {"U": INF, "why": "regula r"}
    if ty <= 1: return {"U": 0.0, "ty": ty}
    if thrho_lo <= ty: return {"U": INF, "why": "D <= y"}
    tb = LQ0f / Lstar
    Fc = np.array([TGm.chernoff_F(c, tb, Lstar) for c in TGm.CC]); Fc = Fc + 1e-9 * np.abs(Fc) + 1e-12
    tauC, cdfs, NBt = TGm.build_C(Lstar, tb, thrho_lo / 2 + 0.01)
    th_in = thrho_lo - 1e-9
    n = int(math.ceil(math.log(ty) / math.log(ratio)))
    t = ratio ** np.arange(n + 1); t[-1] = ty; t = np.minimum(t, ty)
    tI = IV(t)
    lnt = ilog(tI)
    LI = IV(Lstar)
    U = IV(0.0); gmin = 1.0
    for j in range(n):
        g = TGm.gv_dp(float(t[j + 1]), th_in, tauC, cdfs, NBt, Fc, tb) - MARG
        if g <= 0: return {"U": INF, "why": "brak G przy t = %.4f" % t[j + 1]}
        gmin = min(gmin, g)
        w = IV(2.0) / IV(g)
        La = IV(float(t[j])) * LI; Lb = IV(float(t[j + 1])) * LI
        dl = IV(float(lnt.hi[j + 1])) - IV(float(lnt.lo[j]))
        e = IV(0.2) / (La * La * La) + IV(0.2) / (Lb * Lb * Lb) + IV(0.2) * (IV(1.0) + IV(1.0) / La) * dl / (La * La)
        U = U + IV(float((w * (dl + e)).hi))
    U_hi = float(U.hi)
    # reszty i E2 przy L* (maleja z m, warunki ponizej)
    eS = (IV(ETA) / (LQ0 * LQ0 * LQ0) + IV(ETA) / (LQ0 * LQ0 * LQ0) + IV(0.1) * (IV(1.0) + IV(1.0) / LQ0) / (LQ0 * LQ0))
    lnVz_low = float((IV(R.lnV.lo[R.nq]) - K * (ilog(LI) - ilog(LQ0) + eS)).lo)
    lnX_lo = float((IV(rho_lo) * LI).lo)
    lnD_hi = float((thrho * LI).hi)
    lny_hi = float((IV(ty) * LI).hi)
    lnPi1 = IV(R.EXR_hi[-1]) + IV(6.0) * (ilog(LI) - ilog(LQ0) + eS)      # ln prod_{q<z} (1 + 6/q) w gore
    a1 = IV(lny_hi)                                                      # liczba p < y <= y
    a2 = IV(lnD_hi) + ilog(ilog(IV(ty)) + IV(0.01)) + lnPi1             # D sum_{z<=p<y} 1/p prod (1 + 6/q)
    mx = max(float(a1.hi), float(a2.hi))
    lnrem = LN2 + IV(mx) + ilog(iexp(IV(a1.hi) - IV(mx)) + iexp(IV(a2.hi) - IV(mx)))
    rem = float(iexp(IV(min(float((lnrem - IV(lnX_lo) - IV(lnVz_low)).hi), 700.0))).hi)
    numax = 2 * a + 1
    e2a = IV(2.0) / IV(float(iexpm1(LI).lo))
    e2b = IV(3.0 * numax) * iexp(IV(min(float((IV(lny_hi) - IV(lnX_lo)).hi), 700.0)))
    E2 = float(((e2a + e2b) * iexp(IV(-lnVz_low))).hi)
    mono = {"rem_D": float(((IV(1.0) - IV(theta2)) * IV(rho_lo)).lo) > float(((IV(6.0) + K + IV(1.0)) / LI).hi),
            "rem_y": float((IV(rho_lo) - IV(ty)).lo) > float(((K + IV(1.0)) / LI).hi)}
    return {"U": U_hi, "rem": rem, "E2": E2, "ty": ty, "rho_lo": rho_lo, "thrho_lo": thrho_lo, "mono": mono,
            "g_min": gmin, "cells": n}

def tail_iv_w(r, h, a, log10m, theta1s=(0.85, 0.9, 0.95), theta2s=(0.8, 0.85, 0.9, 0.95)):
    Lstar = float(((IV(log10m) * LN10 + LN2) / IV(float(a))).lo)        # ln z(m*) >= L*, jak w tail_iv_g z k = a - 1
    Rr = r - h
    best_low = None; lows = {}
    for th1 in theta1s:
        lo = TI.tail(a - 1, th1, log10m)
        lows[th1] = lo.get("val_lo") if lo.get("ok") else lo.get("why")
        if lo.get("ok"):
            v = lo["val_lo"]
            if best_low is None or v > best_low[0]: best_low = (v, th1)
    if best_low is None: return {"ok": False, "why": "dolne oszacowanie nie przechodzi", "lows": lows}
    best = None; ups = {}
    for th2 in theta2s:
        u = U_tail_iv(a, h, Rr, th2, Lstar)
        ups[th2] = u.get("U")
        if not math.isfinite(u["U"]): continue
        if not all(u["mono"].values()): continue
        W = IV(best_low[0]) - (IV(u["U"]) + IV(u["rem"]) + IV(u["E2"])) / IV(float(h + 1))
        Wl = float(W.lo)
        if best is None or Wl > best["W_lo"]:
            best = {"W_lo": Wl, "S_low": best_low[0], "theta1": best_low[1], "theta2": th2, **u}
    if best is None: return {"ok": False, "why": "gorne oszacowanie nie przechodzi", "lows": lows, "ups": ups}
    best.update(ok=bool(best["W_lo"] > 0), r=r, h=h, a=a, log10m_star=log10m, Lstar=Lstar, lows=lows, ups=ups)
    return best

if __name__ == "__main__":
    r, h, a, lm = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    res = tail_iv_w(r, h, a, lm)
    def cv(x):
        if isinstance(x, dict): return {str(k): cv(v) for k, v in x.items()}
        if isinstance(x, np.ndarray): return x.tolist()
        if isinstance(x, (np.floating, np.integer, np.bool_)): return x.item()
        return x
    res = cv(res)
    print(json.dumps(res, indent=1))
    if len(sys.argv) > 5: json.dump(res, open(sys.argv[5], "w"), indent=1)
