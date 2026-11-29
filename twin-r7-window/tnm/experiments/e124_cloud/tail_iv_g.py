"""E124 (D12): lemat ogona E117 (tail_iv.py) z dokladnym G z E121 (tail_g.py) w drobnych komorkach, margines MARG = 1e-8.
E117 (D9): lemat ogona z E116 (tail_rig.py) w arytmetyce przedzialowej.
Ta sama konstrukcja: jedno oszacowanie dla wszystkich m z ln z >= L*; tu kazda wielkosc ma dolne i gorne oszacowanie,
a na koncu sprawdzam dolne oszacowanie wartosci. Uzycie: tail_iv.py k log10_m* theta wynik.json"""
import json, math, sys
import numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'e117_cloud')); sys.path.insert(0, os.path.join(HERE, '..', 'e121_cloud'))
from iv import IV, iv, iexp, ilog, ilog1p, iexpm1, isum, iein, dn, up, INF
import rig_iv as R
_A = list(sys.argv); sys.argv = ['x']
import tail_g as TGm
sys.argv = _A
MARG = 1e-8
LQ0f = float(np.log(1e7))

LQ0, ETA, K = R.LQ0, R.ETA, R.K
LN2, LN8 = R.LN2, R.LN8
CG = np.logspace(-3, 2.5, 221)
EIN_CG = iein(IV(CG))
EIN_CG2 = iein(IV(CG / 2))

def lnT_bound(t_hi, Lb_min, thrho_lo):
    """Gorne oszacowanie ln T dla p w komorce z t <= t_hi, ln p >= Lb_min, sigma = c/ln p (wektor po c z CG)."""
    Lbm = IV(Lb_min)
    sg_max = (IV(CG) / Lbm).hi
    Lh = max(Lb_min / 2, float(LQ0.hi))
    LhI = IV(Lh)
    # calka bledu: J <= Ein(c/2) (1/LQ0^2 - 1/Lh^2) + Ein(c)/Lh^2 (J rosnie z czescia ponizej Lh, ta jest <= Ein(c/2))
    coef = IV(1.0) / (LQ0 * LQ0) - IV(1.0) / (LhI * LhI)
    coef = IV(np.maximum(coef.lo, 0.0), np.maximum(coef.hi, 0.0))
    J = IV(EIN_CG2.hi) * coef + IV(EIN_CG.hi) / (LhI * LhI)
    err = (IV(ETA) * iexpm1(IV(np.minimum(CG, 700))) / (Lbm * Lbm * Lbm)
           + IV(ETA) * iexpm1(IV(sg_max) * LQ0) / (LQ0 * LQ0 * LQ0)
           + IV(0.2) * (IV(1.0) + IV(sg_max) + IV(1.0) / LQ0) * J)
    main = -(IV(CG / 2) * (IV(thrho_lo) / IV(t_hi) - IV(1.0)))
    out = main + IV(R.EXG_up(sg_max)) + IV(2.0) * (IV(EIN_CG.hi) + err)
    return np.where(np.isnan(out.hi), INF, out.hi)

def tail(k, theta, log10m, t0=0.01, ratio_fine=1.002, ratio_coarse=1.05):
    Lstar = float(((IV(log10m) * R.LN10 + LN2) / IV(float(k + 1))).lo)   # ln z(m*) >= Lstar; dokladna liczba float
    ell = IV(float(k + 1)) * IV(Lstar) - LN2                               # ln m przy ln z = Lstar
    rho = IV(float(k + 1)) * (IV(0.5) * ell - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * ell))) / (LN2 + ell)
    thrho = IV(theta) * rho
    rho_lo, thrho_lo = float(rho.lo), float(thrho.lo)
    if Lstar < float(LQ0.hi): return {"ok": False, "why": "L* < ln Q0"}
    t0 = max(t0, float((LQ0 / IV(Lstar)).hi))
    eS = (IV(ETA) / (LQ0 * LQ0 * LQ0) + IV(ETA) / (LQ0 * LQ0 * LQ0) + IV(0.1) * (IV(1.0) + IV(1.0) / LQ0) / (LQ0 * LQ0)).hi
    # drobne komorki
    n = int(math.ceil(math.log(1 / t0) / math.log(ratio_fine)))
    t = t0 * ratio_fine ** np.arange(n + 1); t[-1] = 1.0; t = np.minimum(t, 1.0)
    M = np.empty(n)
    # E124: rozklad z tail_g (Chernoff dla q < z^tb, zlozony Poisson dla reszty), F_c w gore, dystrybuanty minus MARG
    tb = float(LQ0f) / Lstar
    Fc = np.array([TGm.chernoff_F(c, tb, Lstar) for c in TGm.CC]); Fc = Fc + 1e-9 * np.abs(Fc) + 1e-12
    tauC, cdfs, NBt = TGm.build_C(Lstar, tb, thrho_lo / 2 + 0.01)
    used = 0
    for j in range(n):
        lnT = float(np.min(lnT_bound(t[j + 1], t[j + 1] * Lstar, thrho_lo)))
        lnratio = K * (-ilog(IV(t[j])) + IV(2 * eS))
        lndT = INF
        if lnT < 0:
            x = IV(lnT); lndT = float((x - ilog1p(-iexp(x))).hi)
        g = TGm.gv_dp(t[j + 1], thrho_lo, tauC, cdfs, NBt, Fc, tb) - MARG
        lndG = float(ilog(IV(up(1.0 - g)) / IV(g)).hi) if g > 0 else INF
        if lndG < lndT: used += 1
        lnd = min(lndT, lndG)
        if not np.isfinite(lnd): return {"ok": False, "why": "brak oszacowania G w komorce t = %.4f" % t[j + 1]}
        val = IV(2.0) * iexp(lnratio + IV(lnd))
        M[j] = val.hi
    lnstep = ilog(IV(t[1:])) - ilog(IV(t[:-1]))
    fine_main = float(isum(IV(M) * lnstep).hi)
    dM = IV(M[1:]) - IV(M[:-1])
    tv = isum(IV(np.maximum(np.abs(dM.lo), np.abs(dM.hi))))
    fine_err = float((IV(eS) * (IV(M[0]) + IV(M[-1]) + tv)).hi)
    # grube komorki
    coarse = IV(0.0); th = t0; tail_r = None
    lnrc = ilog(IV(ratio_coarse))
    for i in range(100000):
        tl = th / ratio_coarse
        Lb_min = max(float(LQ0.hi), th * Lstar)
        lb = lnT_bound(th, Lb_min, thrho_lo)
        ic = int(np.argmin(lb)); lnT = float(lb[ic])
        if lnT >= 0: return {"ok": False, "why": "T >= 1 w grubej komorce t = %.3g" % th}
        lnratio = K * (-ilog(IV(tl)) + IV(2 * eS))
        x = IV(lnT)
        term = IV(2.0) * iexp(IV(np.minimum((lnratio + x - ilog1p(-iexp(x))).hi, 700.0))) * (lnrc + IV(2 * eS))
        coarse = coarse + IV(term.hi)
        if term.hi < 1e-40:
            lnr = (K * lnrc - IV(CG[ic] / 2) * IV(thrho_lo) * (IV(ratio_coarse) - IV(1.0)) / IV(th)).hi
            if lnr < math.log(0.5):
                r = float(iexp(IV(lnr)).hi)
                coarse = coarse + IV(term.hi) * IV(r) / (IV(1.0) - IV(r)); tail_r = r
                break
        th = tl
    else:
        return {"ok": False, "why": "grube komorki bez zbieznosci"}
    coarse = float(coarse.hi)
    # p < Q0 dokladnie
    sg_ok = np.array([float((IV(s) * IV(thrho_lo) / IV(2.0)).lo) >= float((K / IV(Lstar)).hi) for s in R.SIG])
    if not sg_ok.any(): return {"ok": False, "why": "brak sigma z malejacym wyrazem"}
    lnxi_lo = (IV(0.5) * (IV(thrho_lo) * IV(Lstar) - R.lnq)).lo
    lnTp = np.full(R.nq, INF)
    for i, s in enumerate(R.SIG):
        if not sg_ok[i]: continue
        lnTp = np.minimum(lnTp, (IV(-s) * IV(lnxi_lo) + IV(R.CGd[i].hi[:R.nq])).hi)
    if float(np.max(lnTp)) >= 0: return {"ok": False, "why": "T >= 1 dla p < Q0"}
    lnVz_low = float((IV(R.lnV.lo[R.nq]) - K * (ilog(IV(Lstar)) - ilog(LQ0) + IV(eS))).lo)
    x = IV(lnTp)
    lndef_hi = (x - ilog1p(-iexp(x))).hi
    exact = float(isum(IV(R.two_q.hi) * iexp(IV(R.lnV.hi[:R.nq]) - IV(lnVz_low) + IV(lndef_hi))).hi)
    # reszty i Legendre
    mono = {"exact": bool(sg_ok.any()),
            "rem_D": float(((IV(1.0) - IV(theta)) * IV(rho_lo)).lo) > float(((IV(7.0) + K) / IV(Lstar)).hi),
            "rem_z": float((IV(rho_lo) - IV(1.0)).lo) > float((K / IV(Lstar)).hi),
            "leg": rho_lo > float((K / IV(Lstar)).hi)}
    if not all(mono.values()): return {"ok": False, "why": "brak monotonicznosci: %s" % mono}
    lnX_lo = float((IV(rho_lo) * IV(Lstar)).lo)
    lnD_hi = float((thrho * IV(Lstar)).hi)
    lnC = R.IV(R.EXR_hi[-1]) + IV(6 * eS) + IV(6.0) * (ilog(IV(Lstar)) - ilog(LQ0))
    a1 = LN2 + IV(Lstar)
    a2 = LN2 + IV(lnD_hi) + lnC + ilog(ilog(IV(Lstar)) + IV(2.0))
    m = max(float(a1.hi), float(a2.hi))
    lnrem = IV(m) + ilog(iexp(IV(a1.hi) - IV(m)) + iexp(IV(a2.hi) - IV(m)))
    rem = float(iexp(IV(np.minimum((lnrem - IV(lnX_lo) - IV(lnVz_low)).hi, 700.0))).hi)
    leg = float(iexp(IV(np.minimum((-IV(lnX_lo) - IV(lnVz_low)).hi, 700.0))).hi)
    v = IV(1.0) - IV(fine_main) - IV(fine_err) - IV(coarse) - IV(exact) - IV(rem) - IV(leg)
    return {"ok": bool(v.lo > 0), "val_lo": float(v.lo), "monotone": mono, "fine_main_hi": fine_main, "fine_err_hi": fine_err,
            "coarse_hi": coarse, "exact_hi": exact, "rem_hi": rem, "leg_hi": leg, "rho_star_lo": rho_lo, "eS_hi": eS,
            "k": k, "theta": theta, "Lstar": Lstar, "log10m_star": log10m, "coarse_tail_ratio": tail_r, "fine_cells_dp_better": used, "fine_cells": n}

if __name__ == "__main__":
    k, lm, th = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
    r = tail(k, th, lm)
    def cv(x):
        if isinstance(x, dict): return {a: cv(b) for a, b in x.items()}
        if isinstance(x, np.ndarray): return x.tolist()
        if isinstance(x, (np.floating, np.integer, np.bool_)): return x.item()
        return x
    r = cv(r)
    print(json.dumps(r, indent=1))
    json.dump(r, open(sys.argv[4], "w"), indent=1)
