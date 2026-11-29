"""E121 (D8): ogon m >= m* jak tail_rig.py (E116), ale w drobnych komorkach G V >= max(1 - T (Rankin), P(...)) z rozkladu:
  sum_{q<p} B_q ln q / ln z  =  A (q < z^tb)  +  C (z^tb <= q < p),  tb = LQ0/L*,
  P(A >= u) <= exp(-c u + F_c) (Chernoff), F_c >= sup_{ln z >= L*} ln E e^{c A} (siatka w ln z, monotonicznosc kawalkami),
  C <=_st sum_i tau_{i+1} Poisson(lam_i) po komorkach [tau_i, tau_{i+1}] w t = ln q/ln z, lam_i z Dusartem przy L*,
  G V >= max_u (1 - P(A >= u)) * P(C < (theta rho* - t)/2 - u).
Reszty i Legendre jak tail_rig. Float64.
Uzycie: tail_g.py k log10_m* wynik.json"""
import json, math, sys
import numpy as np
ARGV = list(sys.argv); sys.argv = ["x"]
sys.path.insert(0, "/home/user/mmm/tnm/experiments/e116_cloud")
import tail_rig as TR
from explicit_rig import Q0, LQ0, ETA, LN2, LN8, qr, lnq, nq, lnV, CGd, SIG, EXR, Ein

HT = 2e-4; RC = 1.02
CC = np.array([2.0, 3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 30, 40, 50, 60, 80, 100])

def chernoff_F(c, tb, Lstar):
    """F_c >= sup_{y >= L*} [ln prod_{q<Q0} (1 + (2/q)(q^{c/y} - 1)) + 2 (Ein(c tb) - Ein(c LQ0/y) + blad(y))]."""
    ys = Lstar * 1.05 ** np.arange(400)
    best = -np.inf
    for i in range(len(ys)):
        y0 = ys[i]; y1 = ys[i + 1] if i + 1 < len(ys) else np.inf
        sg = c / y0
        lb = tb * y0          # ln dolnego konca przedzialu Q0..z^tb przy y0 (>= LQ0)
        err = (ETA * np.expm1(c * tb) / max(lb, LQ0) ** 3 + ETA * np.expm1(sg * LQ0) / LQ0 ** 3
               + 0.2 * (1 + sg + 1 / LQ0) * Ein(c * tb) / LQ0 ** 2)
        e_lo = Ein(c * LQ0 / y1) if np.isfinite(y1) else 0.0
        v = float(TR.EXG_up(sg)) + 2 * (float(Ein(c * tb)) - float(e_lo) + float(err))
        best = max(best, v)
    return best

def build_C(Lstar, tb, Lmax):
    """Stany rozkladu C na granicach tau_i (dystrybuanty), tau_0 = tb, iloraz RC, do 1."""
    n = int(math.ceil(math.log(1 / tb) / math.log(RC)))
    tau = tb * RC ** np.arange(n + 1); tau[-1] = 1.0
    NBt = int(math.ceil(Lmax / HT)) + 1
    pmf = np.zeros(NBt); pmf[0] = 1.0
    cdfs = [np.cumsum(pmf) - 1e-9]
    for i in range(n):
        la, lb = tau[i] * Lstar, tau[i + 1] * Lstar
        e = 0.2 / la ** 3 + 0.2 / lb ** 3 + 0.1 * (1 + 1 / la) * (1 / la ** 2 - 1 / lb ** 2)
        lam = (2 + 4 / Q0) * (math.log(tau[i + 1] / tau[i]) + e)
        v = int(math.ceil(tau[i + 1] / HT + 1e-9))
        new = math.exp(-lam) * pmf; pk = math.exp(-lam); k = 0
        while True:
            k += 1; pk *= lam / k
            if k * v >= NBt or pk < 1e-18: break
            new[k * v:] += pk * pmf[:NBt - k * v]
        pmf = new
        cdfs.append(np.cumsum(pmf) - 1e-9)
    return tau, np.array(cdfs), NBt

def gv_dp(t_hi, thrho, tau, cdfs, NBt, Fc, tb):
    """Dolne oszacowanie G V dla p <= z^t_hi."""
    L = (thrho - t_hi) / 2
    if L <= 0: return 0.0
    i = int(np.searchsorted(tau, t_hi, side="left")) if t_hi > tb else 0
    i = min(i, len(tau) - 1)
    us = np.linspace(0, L, 401)[1:]
    pA = 1 - np.min(np.exp(np.minimum(-CC[:, None] * us[None, :] + Fc[:, None], 0.0)), axis=0)
    k = np.ceil((L - us) / HT - 1e-12).astype(np.int64) - 1
    k = np.minimum(k, NBt - 1)
    pC = np.where(k < 0, 0.0, np.maximum(cdfs[i][np.maximum(k, 0)], 0.0))
    return float(np.max(np.maximum(pA, 0.0) * pC))

def tail(k, theta, Lstar, t0=0.01, ratio_fine=1.002, ratio_coarse=1.05):
    ell = (k + 1) * Lstar - LN2
    rho = (k + 1) * (0.5 * ell - LN8 + math.log1p(-4 * math.exp(-0.5 * ell))) / (LN2 + ell)
    thrho = theta * rho
    if Lstar < LQ0: return {"ok": False, "why": "L* < ln Q0"}
    tb = LQ0 / Lstar
    Fc = np.array([chernoff_F(c, tb, Lstar) for c in CC])
    tau, cdfs, NBt = build_C(Lstar, tb, thrho / 2 + 0.01)
    t0 = max(t0, LQ0 / Lstar)
    eS = ETA / (min(t0 * Lstar, LQ0)) ** 3 + ETA / LQ0 ** 3 + 0.1 * (1 + 1 / LQ0) / LQ0 ** 2
    n = int(math.ceil(math.log(1 / t0) / math.log(ratio_fine)))
    t = t0 * ratio_fine ** np.arange(n + 1); t[-1] = 1.0; t = np.minimum(t, 1.0)
    M = np.empty(n); used_dp = 0
    for j in range(n):
        lnT = float(np.min(TR.lnT_bound(TR.CG, t[j + 1], t[j + 1] * Lstar, thrho)))
        dT = math.exp(lnT) / -math.expm1(lnT) if lnT < 0 else math.inf
        g = gv_dp(t[j + 1], thrho, tau, cdfs, NBt, Fc, tb)
        dG = (1 - g) / g if g > 0 else math.inf
        d = min(dT, dG)
        if dG < dT: used_dp += 1
        if not math.isfinite(d): return {"ok": False, "why": "brak oszacowania G w komorce t = %.4f" % t[j + 1]}
        lnratio = TR.K * (-math.log(t[j]) + 2 * eS)
        M[j] = 2 * math.exp(lnratio) * d
    fine_main = float(np.sum(M * np.log(t[1:] / t[:-1])))
    fine_err = eS * (abs(M[0]) + abs(M[-1]) + float(np.sum(np.abs(np.diff(M)))))
    # grube komorki i p < Q0, reszty: jak tail_rig (Rankin) (reszty |r_d| <= 2^nu(d))
    base = TR.tail(k, theta, Lstar, t0=t0, ratio_fine=ratio_fine, ratio_coarse=ratio_coarse)
    if "coarse" not in base:
        # tail_rig mogl odpasc w drobnych komorkach (T >= 1); policz czesci grube/dokladne osobno
        base = tail_parts(k, theta, Lstar, t0, ratio_coarse, rho, thrho, eS)
        if not base.get("ok_parts"): return {"ok": False, "why": base.get("why")}
    val = 1 - fine_main - fine_err - base["coarse"] - base["exact"] - base["rem"] - base["leg"]
    return {"ok": bool(val > 0), "val": val, "fine_main": fine_main, "fine_err": fine_err, "coarse": base["coarse"],
            "exact": base["exact"], "rem": base["rem"], "leg": base["leg"], "cells_dp_better": used_dp, "cells": n,
            "rho_star": rho, "k": k, "theta": theta, "Lstar": Lstar, "tb": tb, "Fc_min": float(np.min(Fc)),
            "m_star_log10": ((k + 1) * Lstar - LN2) / math.log(10)}

def tail_parts(k, theta, Lstar, t0, ratio_coarse, rho, thrho, eS):
    """Czesci tail_rig poza drobnymi komorkami (kopie kodu z tail_rig.tail)."""
    coarse = 0.0; th = t0
    for i in range(100000):
        tl = th / ratio_coarse
        Lb_min = max(LQ0, th * Lstar)
        with np.errstate(over="ignore", invalid="ignore"):
            lb = TR.lnT_bound(TR.CG, th, Lb_min, thrho)
        lb = np.where(np.isnan(lb), np.inf, lb)
        ic = int(np.argmin(lb)); lnT = float(lb[ic])
        lnratio = TR.K * (-math.log(tl) + 2 * eS)
        if lnT >= 0: return {"why": "T >= 1 w grubej komorce t = %.3g" % th}
        term = 2 * math.exp(min(700, lnratio + lnT)) / -math.expm1(lnT) * (math.log(ratio_coarse) + 2 * eS)
        coarse += term
        if term < 1e-40:
            lnr = TR.K * math.log(ratio_coarse) - (TR.CG[ic] / 2) * thrho * (ratio_coarse - 1) / th
            if lnr < math.log(0.5):
                r = math.exp(lnr); coarse += term * r / (1 - r); break
        th = tl
    else:
        return {"why": "grube komorki bez zbieznosci"}
    K = TR.K
    sg_ok = SIG * thrho / 2 >= K / Lstar
    if not sg_ok.any(): return {"why": "brak sigma dla p < Q0"}
    lnxi = 0.5 * (thrho * Lstar - lnq)
    lnTp = np.min(-SIG[sg_ok, None] * lnxi[None, :] + CGd[sg_ok, :nq], axis=0)
    if float(np.max(lnTp)) >= 0: return {"why": "T >= 1 dla p < Q0"}
    lnVz_low = lnV[nq] - K * (math.log(Lstar / LQ0) + eS)
    lndef = lnTp - np.log1p(-np.exp(lnTp))
    exact = float(np.sum((2 / qr) * np.exp(lnV[:nq] - lnVz_low + lndef)))
    mono = {"rem_D": (1 - theta) * rho > (7 + K) / Lstar, "rem_z": rho - 1 > K / Lstar, "leg": rho > K / Lstar}
    if not all(mono.values()): return {"why": "brak monotonicznosci %s" % mono}
    lnX = rho * Lstar; lnD = thrho * Lstar
    lnC = EXR[-1] + 6 * eS + 6 * math.log(Lstar / LQ0)
    lnrem = np.logaddexp(LN2 + Lstar, LN2 + lnD + lnC + math.log(math.log(Lstar) + 2))
    rem = math.exp(min(700, lnrem - lnX - lnVz_low)); leg = math.exp(min(700, -lnX - lnVz_low))
    return {"ok_parts": True, "coarse": coarse, "exact": exact, "rem": rem, "leg": leg}

if __name__ == "__main__":
    k, lm = int(ARGV[1]), float(ARGV[2])
    best = None
    for th in (0.8, 0.85, 0.9, 0.95):
        r = tail(k, th, TR.Lstar_of(k, lm))
        print(th, r.get("val"), r.get("why", ""), flush=True)
        if r.get("ok") and (best is None or r["val"] > best["val"]): best = r
    out = best if best is not None else {"ok": False, "k": k, "log10m_star": lm}
    print(json.dumps(out, indent=1, default=float))
    json.dump(out, open(ARGV[3], "w"), indent=1, default=float)
