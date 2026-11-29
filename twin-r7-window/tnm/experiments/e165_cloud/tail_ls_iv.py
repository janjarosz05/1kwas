"""E165 (D27): lemat ogona (k,k) z E147 (e147_cloud/tail_ls_k.py) w arytmetyce przedzialowej E117 (e117_cloud/iv.py).
Ten sam lemat: S(A, z)/(X V(z)) >= 1 - sum_{p<z} (2/p)(V(p)/V(z)) d_p - reszty - Legendre, jedno oszacowanie dla wszystkich
ln z >= L* (ogon) albo dla ln z w [L*, L1] (odcinek); w kazdej drobnej komorce t = ln p/ln z mniejsze z
  d_p = 1/(G V) - 1 (Selberg, poziom D = X^theta)  i  d_p = c_p/(G V) - 1 (wielkie sito, Q^2 = eps X/p, eps z siatki),
a G V >= max(1 - T (Rankin), P(suma < prog)) z rozkladu: q < 1e7 dokladnie (dp_g.npz z E121), q >= 1e7 komorkami Poissona,
w ogonie jednostajnym q w [1e7, z^1e-4) Chernoffem.
Co jest tu scisle, a w E147 nie bylo:
  * kazda wielkosc ma oszacowanie z wlasciwej strony (iv.py: 1 ulp na zewnatrz, exp/log wzglednie 1e-12, sumy Highama);
  * rozklad: masa poczatkowa = przyrosty monotonicznej obwiedni FQ0 zaokraglone w dol (FQ0 = dystrybuanta DP minus 1e-9,
    blad DP < 4e-10, patrz E124); przesuniecia na siatce HT liczone dokladnie ulamkami (najmniejsze v z v HT >= wartosc);
    wagi Poissona e^-lam lam^k/k! zaokraglane w dol przy lam zaokraglonym w gore; obciecie szeregu i masa poza siatka
    tylko zmniejszaja dystrybuante; zaokraglenia splotu (liczby nieujemne, blad wzgledny <= (K+3) u na komorke) i sumy
    czesciowej pokrywa czynnik (1 - 1e-10) (sprawdzany) i margines MARG = 1e-8;
  * lambda komorki [tau_i, tau_i+1]: sum_{q w komorce, q >= Q0} 1/q <= ln(tau_i+1/tau_i) + 0,4/la^3
    + 0,1 (1 + 1/la)(1 - (tau_i/tau_i+1)^2)/la^2, la = max(tau_i L*, ln Q0): supremum po wszystkich L >= L*, takze gdy
    komorka przecina Q0 (E147 liczyl wyraz calkowy przy L*, gdzie bywal zerem);
  * Chernoff czesci q w [Q0, z^tau): ln E e^{cA} <= 2 Ein(c tau) + expm1(c tau) (1,3334/ln^3 Q0 + 0,2/ln^2 Q0)
    (Dusart |theta(x) - x| < 0,2 x/ln^2 x; wyrazy brzegowe 2 * 0,2/ln^3, calka 0,2 [1/ln^3 + 1/(3 ln^3) + 1/(2 ln^2)];
    E147 mial 1,2/ln^3 Q0 bez wyrazu 1/ln^2).
Czesci grube (t < t0), p < Q0, reszty Selberga i Legendre: kod z e117_cloud/tail_iv.py (te same wzory co tail_g.tail_parts).
Uzycie: tail_ls_iv.py k theta wynik.json odcinki log10m_od log10m_do R   |   tail_ls_iv.py k theta wynik.json ogon log10m"""
import json, math, os, sys, time
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e117_cloud"))
ARGV = list(sys.argv); sys.argv = ["x"]
from iv import IV, iexp, ilog, ilog1p, iexpm1, isum, iein, dn, up, INF
import rig_iv as R
import tail_iv as TI

LQ0, ETA, K, LN2, LN8 = R.LQ0, R.ETA, R.K, R.LN2, R.LN8
CG = TI.CG
HT = 1e-4
MARG = 1e-8
RELTOT = 1e-10
TAU_TINY = 1e-4
DP = np.load(os.path.join(HERE, "..", "..", "..", "results", "tnm", "e121", "cloud", "dp_g.npz"))
H = float(DP["H"]); FQ0 = np.array(DP["cdf"][-1], float)
assert int(DP["cps"][-1]) == 10 ** 7
CCT = np.array([100.0, 200, 500, 1000, 2000, 5000, 10000, 20000])
EPS = np.array([1e-12, 1e-11, 1e-10, 3e-10, 1e-9, 3e-9, 1e-8, 3e-8, 1e-7, 3e-7, 1e-6, 1e-5, 1e-4, 1e-3])
LQ0_3 = LQ0 * LQ0 * LQ0; LQ0_2 = LQ0 * LQ0
TWO = IV(2.0) + IV(4.0) / IV(1e7)        # -ln(1 - 2/q) <= (2 + 4e-7)/q dla q >= 1e7


def ceil_ratio(x, h):
    """Najmniejsza liczba calkowita v z v*h >= x (dokladnie: liczby float jako ulamki)."""
    return int(math.ceil(Fraction(x) / Fraction(h)))


def kbelow(L):
    """Indeksy k z k*HT < L (L: dolne oszacowania); -1, gdy takiego nie ma."""
    L = np.asarray(L, float)
    return np.ceil(L / HT * (1 - 1e-12)).astype(np.int64) - 1


def build_dist(Lstar, Lmax, tau_min, t_split=0.005, rc_lo=1.05, rc_hi=1.005):
    """Dolne oszacowania dystrybuant sumy S_male/ln z + sum_i tau_{i+1} N_i na siatce HT, wazne dla kazdego ln z >= L*
    (cdfs[i][k] <= P(suma <= k HT) po komorkach do tau_K[i])."""
    NBt = int(math.ceil(Lmax / HT)) + 1
    c = np.maximum.accumulate(np.maximum(FQ0, 0.0))
    pq = np.maximum(dn(np.diff(np.concatenate([[0.0], c]))), 0.0)
    den = Fraction(Lstar) * Fraction(HT); fH = Fraction(H)
    b = np.array([math.ceil(j * fH / den) for j in range(len(pq))], dtype=np.int64)
    pmf = np.zeros(NBt); ok = b < NBt
    np.add.at(pmf, b[ok], pq[ok])
    relerr = (int(Lstar * HT / H) + 4) * 1.2e-16          # do tylu mas trafia do jednego wezla siatki
    taus = [tau_min]
    while taus[-1] < 1.0:
        r = rc_lo if taus[-1] < t_split else rc_hi
        taus.append(min(taus[-1] * r, 1.0))
    keep_tau = []; cdfs = []; lam_sum = 0.0
    for i in range(len(taus) - 1):
        la = IV(max(float(dn(taus[i] * Lstar)), float(LQ0.lo)))
        r2 = IV(taus[i]) / IV(taus[i + 1])
        e = IV(0.4) / (la * la * la) + IV(0.1) * (IV(1.0) + IV(1.0) / la) * (IV(1.0) - r2 * r2) / (la * la)
        lam = float((TWO * (ilog(IV(taus[i + 1])) - ilog(IV(taus[i])) + e)).hi)
        lam_sum += lam
        v = ceil_ratio(taus[i + 1], HT)
        p0 = float(iexp(IV(-lam)).lo)
        new = p0 * pmf; pk = p0; k = 0
        while True:
            k += 1; pk = float(dn(dn(pk * lam) / k))
            if k * v >= NBt or pk < 1e-18: break
            new[k * v:] += pk * pmf[:NBt - k * v]
        relerr += (k + 3) * 1.2e-16
        pmf = new
        if taus[i + 1] >= t_split:
            keep_tau.append(taus[i + 1])
            cdfs.append(np.maximum(dn(np.cumsum(pmf) * (1 - RELTOT)) - MARG, 0.0))
    relerr += NBt * 1.2e-16
    assert relerr < RELTOT, relerr
    return {"tau": np.array(keep_tau), "cdf": np.array(cdfs), "NBt": NBt, "cells": len(taus) - 1, "lam_sum": lam_sum,
            "relerr": relerr, "mass": float(cdfs[-1][-1])}


def F_tiny_hi(c, tau):
    """Gorne oszacowanie ln E e^{cA}, A = sum_{Q0 <= q < z^tau} B_q ln q/ln z, dla kazdego ln z."""
    y = IV(np.array([c])) * IV(tau)
    return float((IV(2.0) * iein(y) + iexpm1(y) * (IV(1.3334) / LQ0_3 + IV(0.2) / LQ0_2)).hi[0])


def gv(t_hi, thr_lo, D, FT):
    """Dolne oszacowanie G V dla p <= z^t_hi: P(suma_{q<p} B_q ln q/ln z < (thr - t)/2). FT = None: bez czesci Chernoffa."""
    L = float(dn(thr_lo - t_hi)) * 0.5
    if L <= 0: return 0.0
    i = int(np.searchsorted(D["tau"], t_hi, side="left"))
    if i >= len(D["tau"]): return 0.0
    cdf = D["cdf"][i]; NBt = D["NBt"]
    if FT is None:
        k = min(int(kbelow(L)), NBt - 1)
        return float(cdf[k]) if k >= 0 else 0.0
    us = np.linspace(0.0, min(0.05, L), 201)
    arg = up(up(-CCT[:, None] * us[None, :]) + FT[:, None])
    e = iexp(IV(np.minimum(arg, 0.0))).hi
    pA = np.maximum(dn(1.0 - np.min(e, axis=0)), 0.0)
    k = np.minimum(kbelow(dn(L - us)), NBt - 1)
    pC = np.where(k < 0, 0.0, cdf[np.maximum(k, 0)])
    return float(np.max(dn(pA * pC)))


def base_parts(k, theta, Lstar, rho, thrho, t0, eS, ratio_coarse):
    """Grube komorki (t < t0), p < Q0 dokladnie, reszty Selberga i Legendre: kod z e117_cloud/tail_iv.py."""
    rho_lo, thrho_lo = float(rho.lo), float(thrho.lo)
    coarse = IV(0.0); th = t0; tail_r = None
    lnrc = ilog(IV(ratio_coarse))
    for i in range(100000):
        tl = th / ratio_coarse
        Lb_min = max(float(LQ0.lo), float(dn(th * Lstar)))
        lb = TI.lnT_bound(th, Lb_min, thrho_lo)
        ic = int(np.argmin(lb)); lnT = float(lb[ic])
        if lnT >= 0: return {"why": "T >= 1 w grubej komorce t = %.3g" % th}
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
        return {"why": "grube komorki bez zbieznosci"}
    coarse = float(coarse.hi)
    sg_ok = np.array([float((IV(s) * IV(thrho_lo) / IV(2.0)).lo) >= float((K / IV(Lstar)).hi) for s in R.SIG])
    if not sg_ok.any(): return {"why": "brak sigma z malejacym wyrazem"}
    lnxi_lo = (IV(0.5) * (IV(thrho_lo) * IV(Lstar) - R.lnq)).lo
    lnTp = np.full(R.nq, INF)
    for i, s in enumerate(R.SIG):
        if not sg_ok[i]: continue
        lnTp = np.minimum(lnTp, (IV(-s) * IV(lnxi_lo) + IV(R.CGd[i].hi[:R.nq])).hi)
    if float(np.max(lnTp)) >= 0: return {"why": "T >= 1 dla p < Q0"}
    lnVz_low = float((IV(R.lnV.lo[R.nq]) - K * (ilog(IV(Lstar)) - ilog(LQ0) + IV(eS))).lo)
    x = IV(lnTp)
    lndef_hi = (x - ilog1p(-iexp(x))).hi
    exact = float(isum(IV(R.two_q.hi) * iexp(IV(R.lnV.hi[:R.nq]) - IV(lnVz_low) + IV(lndef_hi))).hi)
    mono = {"exact": bool(sg_ok.any()),
            "rem_D": float(((IV(1.0) - IV(theta)) * IV(rho_lo)).lo) > float(((IV(7.0) + K) / IV(Lstar)).hi),
            "rem_z": float((IV(rho_lo) - IV(1.0)).lo) > float((K / IV(Lstar)).hi),
            "leg": rho_lo > float((K / IV(Lstar)).hi)}
    if not all(mono.values()): return {"why": "brak monotonicznosci: %s" % mono}
    lnX_lo = float((IV(rho_lo) * IV(Lstar)).lo)
    lnD_hi = float((thrho * IV(Lstar)).hi)
    lnC = IV(R.EXR_hi[-1]) + IV(6 * eS) + IV(6.0) * (ilog(IV(Lstar)) - ilog(LQ0))
    a1 = LN2 + IV(Lstar)
    a2 = LN2 + IV(lnD_hi) + lnC + ilog(ilog(IV(Lstar)) + IV(2.0))
    m = max(float(a1.hi), float(a2.hi))
    lnrem = IV(m) + ilog(iexp(IV(a1.hi) - IV(m)) + iexp(IV(a2.hi) - IV(m)))
    rem = float(iexp(IV(np.minimum((lnrem - IV(lnX_lo) - IV(lnVz_low)).hi, 700.0))).hi)
    leg = float(iexp(IV(np.minimum((-IV(lnX_lo) - IV(lnVz_low)).hi, 700.0))).hi)
    return {"ok_parts": True, "coarse": coarse, "exact": exact, "rem": rem, "leg": leg, "mono": mono, "coarse_tail_ratio": tail_r}


def tail_ls_iv(k, theta, Lstar, L1=None, t0=0.01, ratio_fine=1.002, ratio_coarse=1.05):
    """L1 = None: wszystkie ln z >= L*; L1: tylko ln z w [L*, L1]. Lstar, L1: dokladne liczby float."""
    kk = IV(float(k + 1))
    ell = kk * IV(Lstar) - LN2
    rho = kk * (IV(0.5) * ell - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * ell))) / (LN2 + ell)
    thrho = IV(theta) * rho
    rho_lo, thrho_lo = float(rho.lo), float(thrho.lo)
    if Lstar < float(LQ0.hi): return {"ok": False, "why": "L* < ln Q0"}
    tiny = L1 is None
    tau_min = TAU_TINY if tiny else float(dn(float(LQ0.lo) / L1))
    D = build_dist(Lstar, float(rho.hi) / 2 + 0.01, tau_min)
    FT = np.array([F_tiny_hi(c, TAU_TINY) for c in CCT]) if tiny else None
    t0 = max(t0, float((LQ0 / IV(Lstar)).hi))
    eS = float((IV(ETA) / LQ0_3 + IV(ETA) / LQ0_3 + IV(0.1) * (IV(1.0) + IV(1.0) / LQ0) / LQ0_2).hi)
    n = int(math.ceil(math.log(1 / t0) / math.log(ratio_fine)))
    t = t0 * ratio_fine ** np.arange(n + 1); t[-1] = 1.0; t = np.minimum(t, 1.0)
    # wielkie sito: prog i stala c_p dla kazdego eps (najgorsze przy L*)
    th_ls = [float((IV(rho_lo) + ilog(IV(e)) / IV(Lstar)).lo) for e in EPS]
    c_tail = float((IV(0.5) * iexp(-(IV(rho_lo) * IV(Lstar)))).hi)
    M = np.empty(n); n_ls = 0; eps_used = []
    for j in range(n):
        tb = float(t[j + 1])
        base = TI.lnT_bound(tb, float(dn(tb * Lstar)), 0.0)            # c/2 + EXG + 2 (Ein + bledy), gorne
        def lnT_at(thr_lo):
            return float(np.min(up(base + (-(IV(CG / 2) * (IV(thr_lo) / IV(tb)))).hi)))
        # Selberg
        x = lnT_at(thrho_lo)
        Th = float(iexp(IV(x)).hi) if x < 0 else INF
        dT = float(up(Th / dn(1.0 - Th))) if Th < 1 else INF
        g = gv(tb, thrho_lo, D, FT)
        dG = float(up(up(1.0 - g) / g)) if g > 0 else INF
        best = min(dT, dG); be = None
        # wielkie sito
        cp = float((IV(1.0) + iexp((IV(tb) - IV(rho_lo)) * IV(Lstar)) + IV(c_tail)).hi)
        for ie, eps in enumerate(EPS):
            x2 = lnT_at(th_ls[ie])
            g1 = float(dn(1.0 - float(iexp(IV(x2)).hi))) if x2 < 0 else 0.0
            gg = max(g1, gv(tb, th_ls[ie], D, FT))
            if gg > 0:
                d = float(up(up(up(cp + eps) / gg) - 1.0))
                if d < best: best = d; be = eps
        if be is not None: n_ls += 1; eps_used.append(be)
        if not math.isfinite(best): return {"ok": False, "why": "brak oszacowania G w komorce t = %.4f" % tb}
        lnratio = K * (-ilog(IV(t[j])) + IV(2 * eS))
        M[j] = float((IV(2.0) * iexp(lnratio) * IV(best)).hi)
    lnstep = ilog(IV(t[1:])) - ilog(IV(t[:-1]))
    fine_main = float(isum(IV(M) * lnstep).hi)
    dM = IV(M[1:]) - IV(M[:-1])
    tv = isum(IV(np.maximum(np.abs(dM.lo), np.abs(dM.hi))))
    fine_err = float((IV(eS) * (IV(M[0]) + IV(M[-1]) + tv)).hi)
    bp = base_parts(k, theta, Lstar, rho, thrho, t0, eS, ratio_coarse)
    if not bp.get("ok_parts"): return {"ok": False, "why": bp.get("why")}
    v = IV(1.0) - IV(fine_main) - IV(fine_err) - IV(bp["coarse"]) - IV(bp["exact"]) - IV(bp["rem"]) - IV(bp["leg"])
    l10 = math.log(10)
    return {"ok": bool(v.lo > 0), "val_lo": float(v.lo), "fine_main_hi": fine_main, "fine_err_hi": fine_err,
            "coarse_hi": bp["coarse"], "exact_hi": bp["exact"], "rem_hi": bp["rem"], "leg_hi": bp["leg"], "monotone": bp["mono"],
            "cells": n, "cells_ls": n_ls, "eps_median": float(np.median(eps_used)) if eps_used else None,
            "rho_star_lo": rho_lo, "k": k, "theta": theta, "Lstar": Lstar, "L1": L1, "tau_min": tau_min,
            "dist_cells": D["cells"], "dist_relerr": D["relerr"], "dist_mass": D["mass"], "dist_lam_sum": D["lam_sum"],
            "m_star_log10": ((k + 1) * Lstar - math.log(2)) / l10,
            "m1_log10": ((k + 1) * L1 - math.log(2)) / l10 if L1 else None}


def Lstar_lo(k, log10m):
    """Dokladna liczba float L* <= ln z(m) = ln(2m)/(k+1) dla m = 10^log10m."""
    return float(((IV(log10m) * R.LN10 + LN2) / IV(float(k + 1))).lo)


def _seg(a):
    k, th, L, L1 = a
    t1 = time.time()
    r = tail_ls_iv(k, th, L, L1=L1)
    r["seconds"] = time.time() - t1
    print("%s %.1f..%s val_lo=%s (%.0f s)" % ("odcinek" if L1 else "ogon", r.get("m_star_log10", 0),
          "%.1f" % r["m1_log10"] if r.get("m1_log10") else "inf", r.get("val_lo", r.get("why")), r["seconds"]), flush=True)
    return r


if __name__ == "__main__":
    k, th, outf, mode = int(ARGV[1]), float(ARGV[2]), ARGV[3], ARGV[4]
    if mode == "ogon":
        r = _seg((k, th, Lstar_lo(k, float(ARGV[5])), None))
        json.dump(r, open(outf, "w"), indent=1, default=float)
    else:
        from multiprocessing import Pool
        a, b, Rr = float(ARGV[5]), float(ARGV[6]), float(ARGV[7])
        L = Lstar_lo(k, a); Lend = Lstar_lo(k, b); Ls = [L]
        while Ls[-1] < Lend: Ls.append(Ls[-1] * Rr)          # konce odcinkow: te same liczby float po obu stronach
        jobs = [(k, th, Ls[i], Ls[i + 1]) for i in range(len(Ls) - 1)] + [(k, th, Lend, None)]
        with Pool(int(os.environ.get("E165_PROC", "3"))) as pool:
            res = pool.map(_seg, jobs, chunksize=1)
        segs, tail = res[:-1], res[-1]
        out = {"k": k, "theta": th, "R": Rr, "L_grid": Ls, "L_tail": Lend, "covered": bool(Ls[-1] >= Lend),
               "segments": segs, "all_segments_ok": all(s.get("ok") for s in segs),
               "min_segment_lo": min(s.get("val_lo", -INF) for s in segs), "uniform_tail": tail,
               "all_ok": bool(all(s.get("ok") for s in segs) and tail.get("ok") and Ls[-1] >= Lend)}
        json.dump(out, open(outf, "w"), indent=1, default=float)
        print(json.dumps({x: out[x] for x in ("all_segments_ok", "min_segment_lo", "covered", "all_ok")}), "ogon", tail.get("val_lo"))
