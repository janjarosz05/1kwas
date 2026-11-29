"""E128 (D15): regula r = 9 sita wazonego z E122 (weighted_g.py, tail_wg.py) w arytmetyce przedzialowej E117/E124.
Parametry (h, a, theta1, theta2) z przebiegu float64 E122; z = e^{lnz_f}, y = e^{lny_f}, lnz_f i lny_f to dokladne liczby float
liczone jak w E122. Sprawdzam w przedzialach, ze (L - h ln z)/ln y < R + 1 (L = gorne ln((m+l)(m+l+2))), czyli regula daje
Omega(n) + Omega(n+2) <= h + R = r. Liczby pierwsze q < z: dokladnie te z ln q < lnz_f (gdyby ktoras lezala w przedziale
niepewnosci wokol lnz_f, rachunek konczy sie bledem).
  W/(X V(z)) >= S_lo - (U_hi + rem_hi + E2_hi)/(h + 1),
S_lo: rig_iv_g (E124) z dowolnym z; U = sum_{z<=p<y} (2/p)/max(1 - T_p, F_z - MARG) (Rankin z iloczynem po q < z i DP minus
MARG = 1e-8 jak E124), komorki p >= Q0 przez wzor Abela z dolnymi i gornymi P(x) = sum 1/q; reszty Selberga i wyrazy nu >= 2
jak E119. Ogon: tail_iv_g (E124) dla S i U_tail_g (E122) w przedzialach.
Uzycie: weighted_iv.py run r9_rows.json wynik.json [czesc n]  |  weighted_iv.py tail r h a log10m theta1 theta2 wynik.json"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("e117_cloud", "e121_cloud", "e122_cloud", "e124_cloud", "e119_cloud"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
_A = list(sys.argv); sys.argv = ["x"]
from iv import IV, iexp, ilog, ilog1p, iexpm1, isum, iein, ilogsumexp_hi, dn, up, gam, INF
import rig_iv as R
import rig_iv_g as RG
import explicit_g as G
import weighted_g as WG
import tail_iv_g as TIG
import tail_g as TGm
import tail_wg as TWG
sys.argv = _A
MARG = 1e-8
LN2, LN8, LN10, LQ0, LQ0f, K = R.LN2, R.LN8, R.LN10, R.LQ0, R.LQ0f, R.K

def nprimes_below(lnz_f):
    """Liczba nieparzystych liczb pierwszych q < e^{lnz_f} (q < 1e7); blad, gdy ln q niepewne wzgledem lnz_f."""
    nlo = int(np.sum(R.lnq.hi < lnz_f)); nhi = int(np.sum(R.lnq.lo < lnz_f))
    if nlo != nhi: raise ValueError("liczba pierwsza w przedziale niepewnosci ln z")
    return nlo

def Lwin_hi(lnm_hi):
    m = IV(lnm_hi)
    return float((IV(2.0) * m + IV(2.0) * ilog1p(IV(0.25) * iexp(IV(-0.5) * m) + IV(2.0) * iexp(-m))).hi)

def lower_iv(lnz_f, a, b, th):
    """Jak rig_iv_g.evaluate_g, ale z = e^{lnz_f} dane. Zwraca (S_lo, lnX_lo, lnVz_low)."""
    lnm_lo = IV(a) * LN10
    lnX = (IV(0.5) * lnm_lo - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * lnm_lo))).lo
    if lnz_f <= LQ0f:
        je = nprimes_below(lnz_f); lnVz_low = float(R.lnV.lo[je])
    else:
        je = R.nq; lnVz_low = None
    cs = R.cells_setup(lnz_f)
    if cs is not None:
        lnVz_low = float((IV(R.lnV.lo[R.nq]) - K * IV(cs["up1"][-1])).lo)
    lnD = IV(th) * IV(lnX)
    if je > 0:
        lp = R.lnq[:je]
        lnxi_lo = np.maximum(dn(lnD.lo - lp.hi), 0.0) * 0.5
        lnxi2_hi = np.maximum(up(lnD.hi - lp.lo), 0.0)
        lnT = np.full(je, INF)
        for i, sg in enumerate(R.SIG):
            lnT = np.minimum(lnT, up((IV(-sg) * IV(lnxi_lo)).hi + R.CGd[i].hi[:je]))
        T = iexp(IV(np.minimum(lnT, 50.0)))
        V = iexp(R.lnV[:je])
        d1 = (IV(1.0) / V - IV(1.0)).hi
        with np.errstate(divide="ignore", invalid="ignore"):
            d2 = np.where(T.hi < 1, up(T.hi / dn(1 - T.hi)), INF)
        Fl = G.Fval(G.CIDX[:je], lnxi_lo) - MARG
        with np.errstate(divide="ignore", invalid="ignore"):
            d3 = np.where(Fl > 0, (IV(1.0) / IV(np.maximum(Fl, 1e-300)) - IV(1.0)).hi, INF)
        dfc = np.minimum(np.minimum(d1, d2), d3)
        fac = iexp(IV(R.lnV.hi[:je]) - IV(lnVz_low)).hi
        term = (IV(R.two_q.hi[:je]) * IV(fac) * IV(dfc)).hi
        lnrem = np.full(je, INF)
        for i, t in enumerate(R.TAU):
            lnrem = np.minimum(lnrem, up((IV(t) * IV(lnxi2_hi)).hi + R.CR[i].hi[:je]))
        lnrem = (LN2 + IV(np.maximum(0.0, lnrem))).hi
        rem = iexp(IV(np.minimum((IV(lnrem) - IV(lnX) - IV(lnVz_low)).hi, 700))).hi
        term = up(term + rem)
        rc = np.cumsum(term[::-1])[::-1]
        g = 2 * gam(je)
        suf = np.concatenate([up(rc * (1 + g)), [0.0]])
    else:
        suf = np.zeros(1)
    cdef, clnR = RG.cells_part_g(cs, lnD, lnVz_low, lnX)
    i1 = np.arange(je + 1, dtype=float)
    leg = iexp(IV(np.minimum((IV(i1) * R.LN3 - IV(lnX) - IV(lnVz_low)).hi, 700))).hi
    remc = float(iexp(IV(min(clnR, 700.0))).hi) if np.isfinite(clnR) else (0.0 if clnR < 0 else INF)
    val = dn(dn(dn(dn(1.0 - suf) - leg) - cdef) - remc)
    j = int(np.argmax(val))
    return float(val[j]), float(lnX), float(lnVz_low)

def p_bounds_iv(Ls):
    LsI = IV(Ls)
    I1 = ilog(LsI) - ilog(LQ0)
    A1 = IV(1.0) + IV(1.0) / LQ0
    dI1 = IV(I1.lo[1:], I1.hi[1:]) - IV(I1.lo[:-1], I1.hi[:-1])
    Eint1 = R.icumsum(IV(0.2) * A1 * dI1 / (IV(Ls[:-1]) * IV(Ls[:-1])))
    e1 = IV(R.ETA) / (LsI * LsI * LsI) + IV(R.ETA) / (LQ0 * LQ0 * LQ0) + Eint1
    lo1 = dn(I1.lo - e1.hi); up1 = up(I1.hi + e1.hi)
    lo1 = np.where(Ls <= LQ0f, 0.0, np.maximum(lo1, 0.0)); up1 = np.where(Ls <= LQ0f, 0.0, up1)
    return lo1, up1

def rankin_z(lnz_f):
    """(sg, Gr_hi, Pi_hi): ln prod_{q<z} (1 + (2/q)(q^sg - 1)) <= Gr, ln prod_{q<z} (1 + 6 q^-tau) <= Pi (tau z R.TAU)."""
    if lnz_f <= LQ0f:
        iz = nprimes_below(lnz_f)
        Gr = np.array([R.CGd[i].hi[iz] for i in range(len(R.SIG))])
        Pi = np.array([R.CR[i].hi[iz] for i in range(len(R.TAU))])
        return R.SIG, Gr, Pi
    cs = R.cells_setup(lnz_f)
    sg = cs["Sg"][:, -1]; Gr = cs["G"][:, -1]
    Pi = np.concatenate([[cs["tau0"][-1]], up(R.EXR_hi[1:] + 6 * cs["SR"][:, -1] * (1 + 1e-15))])
    return sg, Gr, Pi

def upper_iv(lnz_f, lny_f, lnX_lo, lnVz_low, th2, lnm_hi, DC=0.002):
    """Gorne oszacowania (U, reszty, E2) / (X V(z)) dla sumy po z <= p < y."""
    lnD = IV(th2) * IV(lnX_lo)          # D = X^theta2 z X dolnym (dowolny wybor poziomu)
    lnD_lo, lnD_hi = float(lnD.lo), float(lnD.hi)
    if lnD_lo <= lny_f: return INF, INF, INF
    sg, Gr, Pi = rankin_z(lnz_f)
    Fz = WG.Fz_fun(lnz_f)
    main = IV(0.0); lnrems = []
    if lnz_f < LQ0f:
        iz = nprimes_below(lnz_f)
        iy = int(np.sum(R.lnq.lo < min(lny_f, LQ0f)))     # wszystkie p < y (moze kilka wiecej: tylko zwieksza sume)
        lp = R.lnq[iz:iy]
        if iy > iz:
            g2 = np.maximum(dn(lnD_lo - lp.hi), 0.0)         # ln xi^2 z dolu
            lnT = np.full(iy - iz, INF)
            for i in range(len(sg)):
                lnT = np.minimum(lnT, up((IV(-sg[i] / 2) * IV(g2)).hi + Gr[i]))
            gT = np.where(lnT < 0, (-iexpm1(IV(np.minimum(lnT, 0.0)))).lo, 0.0)
            gv = gT
            if Fz is not None: gv = np.maximum(gv, Fz(0.5 * g2) - MARG)
            if np.min(gv) <= 0: return INF, INF, INF
            main = main + isum(IV(R.two_q.hi[iz:iy]) / IV(gv))
            g2h = np.maximum(up(lnD_hi - lp.lo), 0.0)
            lr = np.full(iy - iz, INF)
            for i in range(len(R.TAU)):
                lr = np.minimum(lr, up((IV(R.TAU[i]) * IV(g2h)).hi + Pi[i]))
            lnrems.append((LN2 + IV(np.maximum(0.0, lr))).hi)
        npr_y = iy
    if lny_f > LQ0f:
        a0 = max(lnz_f, LQ0f)
        n = int(math.ceil(math.log(lny_f / LQ0f) / math.log1p(DC)))
        g = LQ0f * (1 + DC) ** np.arange(n + 1)
        Ls = np.unique(np.concatenate([g[g < lny_f], [LQ0f, a0, lny_f]]))
        lo1, up1 = p_bounds_iv(Ls)
        k0 = int(np.searchsorted(Ls, a0))
        Lc = Ls[k0:]; lo, upp = lo1[k0:], up1[k0:]
        Lb = Lc[1:]; La = Lc[:-1]
        g2 = np.maximum(dn(lnD_lo - Lb), 0.0)
        lnT = np.full(len(Lb), INF)
        for i in range(len(sg)):
            lnT = np.minimum(lnT, up((IV(-sg[i] / 2) * IV(g2)).hi + Gr[i]))
        gT = np.where(lnT < 0, (-iexpm1(IV(np.minimum(lnT, 0.0)))).lo, 0.0)
        gv = gT
        if Fz is not None: gv = np.maximum(gv, Fz(0.5 * g2) - MARG)
        if np.min(gv) <= 0: return INF, INF, INF
        w = (IV(2.0) / IV(gv)).hi
        w = np.maximum.accumulate(w)
        dw = up(w[1:] - w[:-1]) if len(w) > 1 else np.zeros(0)     # >= 0
        # sum_cells w_i (P(Lb_i) - P(La_i)) <= w_last P_up(last) - sum dw P_lo(interior) - w_0 P_lo(a0)
        tot = IV(w[-1]) * IV(upp[-1]) - isum(IV(dw) * IV(lo[1:-1])) - IV(w[0]) * IV(lo[0])
        main = main + IV(tot.hi)
        g2h = np.maximum(up(lnD_hi - La), 0.0)
        lr = np.full(len(La), INF)
        for i in range(len(R.TAU)):
            lr = np.minimum(lr, up((IV(R.TAU[i]) * IV(g2h)).hi + Pi[i]))
        lc_up = R.lncnt_up(Lb)
        with np.errstate(over="ignore"):
            cnt = up(iexp(IV(np.minimum(lc_up, 700))).hi - R.cnt_lo(La))
        lncnt = np.where(Lb > 600, Lb, ilog(IV(np.maximum(cnt, 1e-300))).hi)
        lnrems.append(up((LN2 + IV(np.maximum(0.0, lr))).hi + lncnt))
        lnpy = float(ilog(IV(float(R.nq)) + iexp(IV(min(float(R.lncnt_up(np.array([lny_f]))[0]), 700.0)))).hi)
    else:
        lnpy = math.log(max(npr_y, 1)) * (1 + 1e-15)
    rem = 0.0
    if lnrems:
        allr = np.concatenate(lnrems)
        rem = float(iexp(IV(min((IV(ilogsumexp_hi(allr)) - IV(lnX_lo) - IV(lnVz_low)).hi, 700.0))).hi)
    numax = math.floor(float(((IV(Lwin_hi(lnm_hi)) / IV(2.0) + IV(1e-9)) / IV(lnz_f)).hi))   # p^nu <= m + l + 2, ln(m+l+2) <= L/2 + 1e-9
    if lnz_f < LQ0f:
        iz2 = nprimes_below(lnz_f)
        q = IV(R.qr[iz2:])
        sp = float((isum(IV(2.0) / (q * (q - IV(1.0)))) + IV(2.0) / IV(float(R.Q0 - 1))).hi)
    else:
        sp = float((IV(2.0) / iexpm1(IV(min(lnz_f, 700.0)))).hi)
    t1 = iexp(ilog(IV(sp)) - IV(lnVz_low))
    t2 = iexp(IV(min((ilog(IV(3.0 * numax)) + IV(lnpy) - IV(lnX_lo) - IV(lnVz_low)).hi, 700.0)))
    return float(main.hi), rem, float((t1 + t2).hi)

def check_iv(r, h, a, lo10, hi10, th1, th2):
    R_ = r - h
    lnm_hi_f = float((IV(hi10) * LN10).hi)
    lnz_f = (math.log(2) + hi10 * math.log(10)) / a                        # jak E122 (dowolna liczba float)
    L_hi = Lwin_hi(lnm_hi_f)
    lny_f = (L_hi - h * lnz_f) / (R_ + 1) * (1 + 1e-9)
    rule = float(((IV(L_hi) - IV(float(h)) * IV(lnz_f)) / IV(lny_f)).hi)
    if not rule < R_ + 1: return {"ok": False, "why": "regula"}
    S, lnX, lnVz = lower_iv(lnz_f, lo10, hi10, th1)
    mn, rm, e2 = upper_iv(lnz_f, lny_f, lnX, lnVz, th2, lnm_hi_f)
    Wlo = float((IV(S) - (IV(mn) + IV(rm) + IV(e2)) / IV(float(h + 1))).lo)
    return {"W_lo": Wlo, "S_lo": S, "U_hi": mn, "rem_hi": rm, "E2_hi": e2, "rule_hi": rule, "ok": bool(Wlo > 0)}

if __name__ == "__main__":
    if sys.argv[1] == "run":
        rows = json.load(open(sys.argv[2]))["rows"]
        part, npart = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
        out = []
        for i in range(part, len(rows), npart):
            rr = rows[i]; t1 = time.time()
            c = check_iv(rr["r"], rr["h"], int(rr["a"]), rr["log10m_lo"], rr["log10m_hi"], rr["theta1"], rr["theta2"])
            out.append({"i": rr["i"], "log10m_lo": rr["log10m_lo"], "log10m_hi": rr["log10m_hi"], "h": rr["h"], "a": rr["a"],
                        "W_float": rr["W"], **c})
            print(rr["i"], rr["log10m_lo"], "W_iv=%.6f W_float=%.6f %.1fs" % (c.get("W_lo", float("nan")), rr["W"], time.time() - t1), flush=True)
        json.dump({"rows": out}, open(sys.argv[3], "w"), default=float)
