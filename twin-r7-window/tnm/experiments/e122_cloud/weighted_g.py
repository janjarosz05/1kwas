"""E122 (D11): sito wazone z E119 (wagi Kuhna z krotnosciami) z dokladnym G z E121 w obu oszacowaniach.
Dolne S(A, z)/(X V(z)): explicit_g.evaluate z dowolnym z (G_p V(p) >= max(V(p), 1 - T_p, F_c(ln xi_p))).
Gorne S(A_p, z) <= (2X/p)/(G_z(xi_p)) + R_p (Selberg, poziom xi_p^2 = D/p), G_z(xi) V(z) = P(sum_{q<z} B_q ln q < ln xi)
>= max(1 - T_p (Rankin, jak E119), F_z(ln xi_p)), F_z = dystrybuanta w pierwszym punkcie kontrolnym >= z (dp_g dla
z < 1e7, zlozony Poisson z E121 dla z >= 1e7; punkt kontrolny dalej niz z daje wieksza sume, czyli dolne oszacowanie).
W komorkach p >= Q0 waga 2/max(1 - T, F) jest niemalejaca w ln p (obie czesci nierosnace), wiec wzor Abela z E119 dziala.
Reszty, wyrazy nu >= 2 i regula r = h + floor((L - h ln z)/ln y) jak E119. Float64.
Uzycie: weighted_g.py scan r_lo r_hi log10m [...]  |  weighted_g.py run r plan.json przedzialy.json wynik.json [czesc n]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e119_cloud")); sys.path.insert(0, os.path.join(HERE, "..", "e121_cloud"))
import weighted_rig as W
import explicit_g as G
E = W.E
INF = math.inf

def lower_g(lnz, lnm_lo, lnm_hi):
    r = G.evaluate(0, lnm_lo, lnm_hi, lnz=lnz)
    S = max(r["S"], r["L"])
    return S, r["theta"], r["lnX"], r["lnVz_low"]

def Fz_fun(lnz):
    """Zwraca funkcje L -> dolne oszacowanie P(sum_{q<z} B_q ln q < L) (wektorowo) albo None, gdy z poza zasiegiem."""
    if lnz <= E.LQ0:
        c = int(np.searchsorted(G.CPS, math.exp(lnz), side="left"))
        if c >= len(G.CPS): c = len(G.CPS) - 1   # ostatni punkt = wszystkie q < Q0 >= z
        return lambda L: G.Fval(np.full(np.shape(L), c), L)
    c = int(np.searchsorted(G.LB, lnz, side="left"))
    if c >= len(G.LB): return None
    return lambda L: G.Flarge(np.full(np.shape(L), c), L)

def upper_g(lnz, lny, lnX, lnVz_low, theta2, lnm_hi, DC=0.002):
    """Jak W.upper, ale 1/(G V(z)) <= 1/max(1 - T, F_z)."""
    if lny <= lnz: return 0.0, 0.0, 0.0
    lnD = theta2 * lnX
    if lnD <= lny: return INF, INF, INF
    sg, Gr, tau, Pi = W.rankin_sums(lnz)
    Fz = Fz_fun(lnz)
    main = 0.0; lnrems = []
    if lnz < E.LQ0:
        iz = int(np.searchsorted(E.qr, math.exp(lnz))); iy = int(np.searchsorted(E.qr, math.exp(min(lny, E.LQ0))))
        p = E.qr[iz:iy]; lp = E.lnq[iz:iy]
        if len(p):
            lnT = np.min(-(sg[:, None] / 2) * (lnD - lp[None, :]) + Gr[:, None], axis=0)
            gv = -np.expm1(np.minimum(lnT, 0.0))
            if Fz is not None: gv = np.maximum(gv, Fz(0.5 * (lnD - lp)))
            if np.min(gv) <= 0: return INF, INF, INF
            main += float(np.sum((2 / p) / gv))
            lr = W.LN3 + np.maximum(0.0, np.min(tau[:, None] * (lnD - lp[None, :]) + Pi[:, None], axis=0))
            lnrems.append(lr)
        npr_y = iy
    else:
        npr_y = E.nq
    if lny > E.LQ0:
        a0 = max(lnz, E.LQ0)
        n = int(math.ceil(math.log(lny / E.LQ0) / math.log1p(DC)))
        g = E.LQ0 * (1 + DC) ** np.arange(n + 1)
        Ls = np.unique(np.concatenate([g[g < lny], [a0, lny]]))
        lo1, up1 = W.p_bounds(Ls)
        k0 = int(np.searchsorted(Ls, a0))
        Lc = Ls[k0:]; lo, up = lo1[k0:], up1[k0:]
        Lb = Lc[1:]
        lnT = np.min(-(sg[:, None] / 2) * (lnD - Lb[None, :]) + Gr[:, None], axis=0)
        gv = -np.expm1(np.minimum(lnT, 0.0))
        if Fz is not None: gv = np.maximum(gv, Fz(0.5 * (lnD - Lb)))
        if np.min(gv) <= 0: return INF, INF, INF
        w = 2 / gv
        w = np.maximum.accumulate(w)               # zabezpieczenie monotonicznosci (tylko zwieksza wagi)
        dw = np.diff(w)
        main += float(w[-1] * up[-1] - np.sum(dw * lo[1:-1]) - w[0] * lo[0])
        La = Lc[:-1]
        lr = W.LN3 + np.maximum(0.0, np.min(tau[:, None] * (lnD - La[None, :]) + Pi[:, None], axis=0))
        with np.errstate(over="ignore"):
            cnt = np.exp(np.minimum(E.lncnt_up(Lb), 700)) - E.cnt_lo(La)
        lnrems.append(lr + np.log(np.maximum(cnt, 1e-300)))
        npr_y = E.nq + math.exp(min(float(E.lncnt_up(lny)), 700))
    rem = 0.0
    if lnrems:
        allr = np.concatenate(lnrems)
        rem = math.exp(min(float(np.logaddexp.reduce(allr)) - lnX - lnVz_low, 700))
    numax = math.floor((W.Lwin(lnm_hi) / 2 + 1e-12) / lnz)
    if lny > E.LQ0: lnpy = float(np.logaddexp(math.log(E.nq), float(E.lncnt_up(lny))))
    else: lnpy = math.log(max(npr_y, 1))
    if lnz < E.LQ0:
        iz2 = int(np.searchsorted(E.qr, math.exp(lnz)))
        sp = float(W.INV2[-1] - W.INV2[iz2]) + 2 / (E.Q0 - 1)
    else:
        sp = 2 / math.expm1(min(lnz, 700))
    t1 = math.exp(math.log(sp) - lnVz_low)
    t2 = math.exp(min(math.log(3 * max(numax, 1)) + lnpy - lnX - lnVz_low, 700))
    return main, rem, t1 + t2

TH2 = W.TH2

def check_g(r, h, a, lnm_lo, lnm_hi, lowc=None, th2s=TH2):
    R = r - h
    if R < 0: return None
    lnz = (E.LN2 + lnm_hi) / a
    L = W.Lwin(lnm_hi)
    lny = (L - h * lnz) / (R + 1) * (1 + 1e-9)
    if lny <= lnz: return None
    if lowc is not None and lnz in lowc: lo = lowc[lnz]
    else:
        lo = lower_g(lnz, lnm_lo, lnm_hi)
        if lowc is not None: lowc[lnz] = lo
    S, th1, lnX, lnVz_low = lo
    best = None
    for th2 in th2s:
        mn, rm, e2 = upper_g(lnz, lny, lnX, lnVz_low, th2, lnm_hi)
        val = S - (mn + rm + e2) / (h + 1)
        if best is None or val > best["W"]:
            best = {"W": val, "S": S, "theta1": th1, "theta2": float(th2), "U_main": mn, "U_rem": rm, "E2": e2,
                    "lnz": lnz, "lny": lny, "z_over_lnm": lnz / lnm_hi, "y_over_lnm": lny / lnm_hi}
    best.update(r=r, h=h, a=a, ok=bool(best["W"] > 0))
    return best

HS = range(1, 12)
AS = [6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 24.0, 28.0, 32.0, 40.0, 48.0]

def best_for_r(r, lnm_lo, lnm_hi, lowc, hs=HS, as_=AS):
    best = None
    for a in as_:
        for h in hs:
            if h > r: continue
            c = check_g(r, h, a, lnm_lo, lnm_hi, lowc)
            if c is None: continue
            if best is None or c["W"] > best["W"]: best = c
    return best

if __name__ == "__main__":
    if sys.argv[1] == "scan":
        rlo, rhi = int(sys.argv[2]), int(sys.argv[3]); out = []
        for lm in sys.argv[4:]:
            lm = float(lm); lnm = lm * E.LN10; t1 = time.time(); lowc = {}
            for r in range(rlo, rhi + 1):
                b = best_for_r(r, lnm, lnm + 0.25 * E.LN10, lowc)
                print("log10m=%g r=%d W=%.4f h=%d a=%g S=%.4f U=%.4f rem=%.2e E2=%.2e th1=%s th2=%s (%.0fs)" %
                      (lm, r, b["W"], b["h"], b["a"], b["S"], b["U_main"], b["U_rem"], b["E2"], b["theta1"], b["theta2"],
                       time.time() - t1), flush=True)
                out.append({"log10m": lm, **b})
        if os.environ.get("OUT"): json.dump(out, open(os.environ["OUT"], "w"), indent=1, default=float)
        sys.exit(0)
    if sys.argv[1] == "run":
        r = int(sys.argv[2]); plan = json.load(open(sys.argv[3])); ivs = json.load(open(sys.argv[4]))
        part, npart = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (0, 1)
        rows = []
        for i in range(part, len(ivs), npart):
            a_, b_ = ivs[i]; t1 = time.time(); lowc = {}; best = None
            for h, aa in plan:
                c = check_g(r, h, aa, a_ * E.LN10, b_ * E.LN10, lowc)
                if c is None: continue
                if best is None or c["W"] > best["W"]: best = c
                if c["ok"]: break
            rows.append({"i": i, "log10m_lo": a_, "log10m_hi": b_, **best})
            print(r, i, a_, b_, "W=%.4f h=%d a=%g ok=%s %.1fs" % (best["W"], best["h"], best["a"], best["ok"], time.time() - t1), flush=True)
        json.dump({"r": r, "rows": rows}, open(sys.argv[5], "w"), default=float)
