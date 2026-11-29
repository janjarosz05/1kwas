"""E145 (D23): regula Richerta r = 7 (ls_weighted.richert, tryb 2 z E142: wyrazy nu >= 2 z waga w_p) w arytmetyce
przedzialowej iv.py (E117/E124/E128).
Dla przedzialu m w [10^lo, 10^hi] i parametrow (a, b) z przebiegu float E142:
  z = e^{lnz_f}, lnz_f = (ln 2 + hi ln 10)/a (dowolna liczba float), L_hi >= ln((m+l)(m+l+2)) (weighted_iv.Lwin_hi),
  ln y = lny_f >= L_hi/b (sprawdzone w przedzialach), Lam = r + 1 - b.
  Regula (RichertWeight.lean, richert_twin): w(n) = 1 - (1/Lam) sum_{z<=p<y} nu_p(n(n+2)) (1 - ln p/ln y) > 0 i n(n+2)
  z-szorstkie => Omega(n(n+2)) < Lam + ln(n(n+2))/ln y <= Lam + b = r + 1.
  sum_{n sito} w(n) / (X V(z)) >= S_lo - (U_hi + E2_hi)/Lam:
  S_lo: weighted_iv.lower_iv (Selberg z DP, E124), najlepsze z kilku theta;
  U = sum_{z<=p<y} w_p S(A_p, z)/(X V(z)), S(A_p, z)/(X V(z)) <= (2/p) c/gv (wielkie sito, E126):
      Q^2 = e^{lnQ2} (dowolna liczba float >= 1, wybierana jak w E126 z eps z ls_rule.EPS), c = 1 + pQ^2/X + p/X + 1/(2X)
      (malejace w X, wiec X = X_lo), gv = max(1 - T (Rankin, Gr z gory), F_z(ln Q) - MARG (DP, E124)); p < Q0 = 1e7 wprost,
      p >= Q0 w komorkach ln p w (La, Lb]: c przy Lb, waga przy La; sum_c v_c (P(Lb) - P(La)) wzorem Abela z
      dolnymi i gornymi P(x) = sum_{Q0<q<=x} 1/q (weighted_iv.p_bounds_iv), roznice v_c w przedzialach;
  E2 = sum_{z<=p<y} w_p sum_{nu>=2, p^nu <= m+l+2} (2X/p^nu + 3)/(X V(z)) jak ls_weighted.e2_exact(weighted=True):
      p < Q0 wprost (liczba nu z gory), p >= Q0 przez N(u) = pi(e^u) - pi(Q0) z gory (rig_iv.lncnt_up) i Abela.
Uzycie: richert_iv.py run rows_0_79.json wynik.json [czesc n]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("e128_cloud", "e126_cloud", "e117_cloud", "e121_cloud", "e122_cloud", "e124_cloud", "e119_cloud"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
_A = list(sys.argv); sys.argv = ["x"]
import weighted_iv as WI
from iv import IV, iexp, ilog, iexpm1, isum, dn, up, INF
R = WI.R; WG = WI.WG
import explicit_g as G
import ls_rule as LR
sys.argv = _A
MARG = WI.MARG
LN2, LN10, LQ0f = R.LN2, R.LN10, R.LQ0f
THS = [0.5, 0.6, 0.7, 0.8, 0.85, 0.9, 0.95]

def check_Fz(lnz_f):
    """F_z z punktu kontrolnego c >= z: sprawdz, ze c >= e^{lnz_f} takze w przedzialach."""
    c = int(np.searchsorted(G.CPS, math.exp(lnz_f), side="left"))
    if c < len(G.CPS) and not float(G.CPS[c]) >= float(iexp(IV(lnz_f)).hi): raise ValueError("punkt kontrolny DP")
    return WG.Fz_fun(lnz_f)

def gv_lo(lnxi, sg, Gr, Fz):
    """Dolne G_z(xi) V(z) dla ln xi = lnxi (dokladne liczby float >= 0)."""
    lnT = np.full(np.shape(lnxi), INF)
    for i in range(len(sg)):
        lnT = np.minimum(lnT, up((IV(-sg[i]) * IV(lnxi)).hi + Gr[i]))
    gT = np.where(lnT < 0, (-iexpm1(IV(np.minimum(lnT, 0.0)))).lo, 0.0)
    gv = np.maximum(gT, 0.0)
    if Fz is not None: gv = np.maximum(gv, Fz(lnxi) - MARG)
    return gv

def wt_hi(L_lo, lny_f):
    """Gorne 1 - L/ln y (>= 0) dla L >= L_lo."""
    return np.maximum((IV(1.0) - IV(L_lo) / IV(lny_f)).hi, 0.0)

def upper_ls_iv(lnz_f, lny_f, lnX_lo, DC=0.002):
    sg, Gr, Pi = WI.rankin_z(lnz_f)
    Fz = check_Fz(lnz_f)
    tot = IV(0.0); info = {}
    lnXI = IV(lnX_lo)
    small = (IV(0.5) * iexp(-lnXI)).hi
    if lnz_f < LQ0f:
        iz = WI.nprimes_below(lnz_f)
        iy = int(np.sum(R.lnq.lo < min(lny_f, LQ0f)))     # wszystkie p < y (nadmiarowe maja wage 0)
        if iy > iz:
            lp = R.lnq[iz:iy]; lpm = 0.5 * (lp.lo + lp.hi)
            best = np.full(iy - iz, INF)
            for eps in LR.EPS:
                lnQ2 = np.maximum(math.log(eps) + lnX_lo - lpm, 0.0)
                c = (IV(1.0) + iexp(IV(lnQ2) + lp - lnXI) + iexp(lp - lnXI) + IV(small)).hi
                gv = gv_lo(0.5 * lnQ2, sg, Gr, Fz)
                with np.errstate(divide="ignore"):
                    t = np.where(gv > 0, (R.two_q[iz:iy] * IV(c) / IV(np.maximum(gv, 1e-300))).hi, INF)
                best = np.minimum(best, t)
            w = wt_hi(lp.lo, lny_f)
            part = isum(IV(w) * IV(best))
            tot = tot + IV(part.hi); info["U_small"] = float(part.hi); info["n_small"] = iy - iz
    if lny_f > LQ0f:
        a0 = max(lnz_f, LQ0f)
        n = int(math.ceil(math.log(lny_f / LQ0f) / math.log1p(DC)))
        g = LQ0f * (1 + DC) ** np.arange(n + 1)
        Ls = np.unique(np.concatenate([g[g < lny_f], [LQ0f, a0, lny_f]]))
        lo1, up1 = WI.p_bounds_iv(Ls)
        k0 = int(np.searchsorted(Ls, a0))
        Lc = Ls[k0:]; lo, upp = lo1[k0:], up1[k0:]
        La, Lb = Lc[:-1], Lc[1:]
        best = np.full(len(Lb), INF)
        for eps in LR.EPS:
            lnQ2 = np.maximum(math.log(eps) + lnX_lo - Lb, 0.0)
            c = (IV(1.0) + iexp(IV(lnQ2) + IV(Lb) - lnXI) + iexp(IV(Lb) - lnXI) + IV(small)).hi
            gv = gv_lo(0.5 * lnQ2, sg, Gr, Fz)
            with np.errstate(divide="ignore"):
                u = np.where(gv > 0, (IV(2.0) * IV(c) / IV(np.maximum(gv, 1e-300))).hi, INF)
            best = np.minimum(best, u)
        if not np.all(np.isfinite(best)): return INF, info
        v = (IV(wt_hi(La, lny_f)) * IV(best)).hi                  # v_c >= w(p) u_c dla p w komorce c
        if len(v) > 1:
            dv = IV(v[1:]) - IV(v[:-1])
            mid = isum(dv * IV(lo[1:-1], upp[1:-1]))
        else:
            mid = IV(0.0)
        cell = IV(v[-1]) * IV(upp[-1]) - mid - IV(v[0]) * IV(lo[0])
        tot = tot + IV(cell.hi); info["U_cells"] = float(cell.hi); info["n_cells"] = len(v)
    return float(tot.hi), info

def cell_sum_iv(lnY, lny_f, ngrid=400):
    """Gorne sum_{Q0 < p <= e^lnY} (1 - ln p/ln y), lnY <= ln y: w(Y) N(Y) + (1/ln y) int_{LQ0}^{lnY} N(u) du (N(LQ0) = 0)."""
    g = np.linspace(LQ0f, lnY, ngrid + 1)
    cup = iexp(IV(np.minimum(R.lncnt_up(g), 700.0))).hi
    integ = isum(IV(cup[1:]) * (IV(g[1:]) - IV(g[:-1])))
    wY = IV(1.0) - IV(lnY) / IV(lny_f)
    return float((IV(np.maximum(wY.hi, 0.0)) * IV(cup[-1]) + integ / IV(lny_f)).hi)

def e2_iv(lnz_f, lny_f, lnX_lo, lnVz_low, lnm_hi_f):
    lnN = float((IV(WI.Lwin_hi(lnm_hi_f)) / IV(2.0) + IV(1e-9)).hi)   # ln(m + l + 2) <= L/2 + 1e-9
    cnt = IV(0.0); sp = IV(0.0)
    if lnz_f < LQ0f:
        iz = WI.nprimes_below(lnz_f); iy = int(np.sum(R.lnq.lo < min(lny_f, LQ0f)))
        if iy > iz:
            lp = R.lnq[iz:iy]; q = IV(R.qr[iz:iy])
            k = np.maximum(np.floor((IV(lnN) / lp).hi) - 1, 0.0)        # #{nu >= 2: p^nu <= N} z gory
            wv = wt_hi(lp.lo, lny_f)
            cnt = cnt + isum(IV(wv) * IV(k))
            sp = sp + isum(IV(wv) * IV(2.0) / (q * (q - IV(1.0))))
    else:
        raise ValueError("z >= Q0 nie obslugiwane w E145")
    if lny_f > LQ0f:
        sp = sp + IV(2.0) / IV(float(R.Q0 - 1))
        nu = 2
        while lnN / nu > LQ0f * (1 - 1e-12):
            lnY = min(lny_f, float(up(lnN / nu)))
            if lnY > LQ0f: cnt = cnt + IV(cell_sum_iv(lnY, lny_f))
            nu += 1
    t1 = iexp(ilog(sp) - IV(lnVz_low))
    t2 = iexp(IV(min(float((ilog(IV(3.0) * cnt) - IV(lnX_lo) - IV(lnVz_low)).hi), 700.0))) if cnt.hi > 0 else IV(0.0)
    return float((t1 + t2).hi)

def check_richert_iv(r, a, b, lo10, hi10, ths=THS):
    lnm_hi_f = float((IV(hi10) * LN10).hi)
    lnz_f = (math.log(2) + hi10 * math.log(10)) / a
    L_hi = WI.Lwin_hi(lnm_hi_f)
    lny_f = float(up(up((IV(L_hi) / IV(b)).hi)))
    rule = float((IV(L_hi) / IV(lny_f)).hi)
    Lam = r + 1 - b
    if not (rule <= b and Lam > 0): return {"ok": False, "why": "regula"}
    best = None
    for th in ths:
        S, lnX, lnVz = WI.lower_iv(lnz_f, lo10, hi10, th)
        if best is None or S > best[0]: best = (S, lnX, lnVz, th)
    S, lnX, lnVz, th = best
    U, info = upper_ls_iv(lnz_f, lny_f, lnX)
    e2 = e2_iv(lnz_f, lny_f, lnX, lnVz, lnm_hi_f)
    Wlo = float((IV(S) - (IV(U) + IV(e2)) / IV(float(Lam))).lo)
    return {"W_lo": Wlo, "S_lo": S, "theta": th, "U_hi": U, "E2_hi": e2, "Lam": Lam, "lnz_f": lnz_f, "lny_f": lny_f,
            "rule_hi": rule, "ok": bool(Wlo > 0), **info}

if __name__ == "__main__":
    if sys.argv[1] == "run":
        rows = json.load(open(sys.argv[2]))["rows"]
        part, npart = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
        out = []
        for i in range(part, len(rows), npart):
            rr = rows[i]; f = rr["e142"]["m2"]["r7"]; t1 = time.time()
            c = check_richert_iv(7, f["a"], f["b"], rr["log10m_lo"], rr["log10m_hi"])
            out.append({"i": rr["i"], "log10m_lo": rr["log10m_lo"], "log10m_hi": rr["log10m_hi"], "a": f["a"], "b": f["b"],
                        "W_float": f["W"], "S_float": f["S"], "U_float": f["U"], "E2_float": f["E2"], **c})
            print(rr["i"], rr["log10m_lo"], "W_iv=%.6f W_float=%.6f S=%.6f/%.6f U=%.5f/%.5f E2=%.5f/%.5f %.1fs" % (
                c.get("W_lo", float("nan")), f["W"], c.get("S_lo", 0), f["S"], c.get("U_hi", 0), f["U"], c.get("E2_hi", 0), f["E2"],
                time.time() - t1), flush=True)
        json.dump({"rows": out}, open(sys.argv[3], "w"), indent=1, default=float)
