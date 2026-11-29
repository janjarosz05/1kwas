"""E126 (D14): regula (k,k) z E121 (explicit_g.py), ale w gornych oszacowaniach S(A_p, p) dodatkowo arytmetyczne
wielkie sito (Montgomery 1968; biore stala N + Q^2, slabsza od N - 1 + Q^2 Montgomery'ego-Vaughana): zbior w N kolejnych
liczbach calkowitych omijajacy omega(l) klas mod l dla kazdego l | q ma |S| <= (N + Q^2)/L(Q), L(Q) = sum_{q <= Q} mu^2(q) prod_{l | q} omega/(l - omega).
Dla A_p (nieparzyste n w oknie, p | n(n+2)): dwie progresje mod 2p, w kazdej N <= (X + 1/2)/p + 1 wyrazow, omega(l) = 2 dla
nieparzystych l < p, wiec L(Q) = G_p(Q) jak u Selberga i
  S(A_p, p) <= 2 ((X + 1/2)/p + 1 + Q^2)/G_p(Q) = (2X/p) c / G_p(Q),  Q^2 = max(eps X/p, 1),  c = 1 + (pQ^2 + p + 1/2)/X.
G_p(Q) V(p) z dolu jak w E121 (max(V(p), 1 - T, F_c)). Dla kazdego p < Q0 biore min(Selberg z reszta, wielkie sito po
eps z siatki EPS); dla komorek p >= Q0 min po eps w kazdej komorce (wartosc w prawym koncu komorki, funkcje niemalejace
w p), a calosc komorek min(Selberg + reszty, wielkie sito). Float64.
Uzycie: ls_rule.py run k przedzialy.json wynik.json [czesc n]  |  ls_rule.py probe k log10m [log10m ...]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e121_cloud"))
import explicit_g as G
E = G.E
EPS = np.array([1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 0.01, 0.03, 0.1, 0.3, 1.0])

def gv_exact(je, lnxi):
    """Dolne oszacowanie G_p(xi) V(p) dla p = qr[:je] (jak w explicit_g.evaluate)."""
    lnT = np.min(-E.SIG[:, None] * lnxi[None, :] + E.CGd[:, :je], axis=0)
    T = np.exp(np.minimum(lnT, 50.0))
    Vp = np.exp(E.lnV[:je])
    gv = np.where(T < 1, np.maximum(Vp, 1 - T), Vp)
    return np.maximum(gv, G.Fval(G.CIDX[:je], lnxi))

def ls_exact(je, lnX, lnVz_low):
    if je == 0: return np.zeros(0), np.zeros(0)
    p = E.qr[:je]; lp = E.lnq[:je]
    best = np.full(je, np.inf); beps = np.zeros(je)
    for eps in EPS:
        lnQ2 = np.maximum(math.log(eps) + lnX - lp, 0.0)
        c = 1 + np.exp(lnQ2 + lp - lnX) + np.exp(lp - lnX) + 0.5 * math.exp(-lnX)
        gv = gv_exact(je, 0.5 * lnQ2)
        t = (2 / p) * np.exp(E.lnV[:je] - lnVz_low) * (c / gv - 1)
        better = t < best
        best = np.where(better, t, best); beps = np.where(better, eps, beps)
    return best, beps

def cells_ls(cs, lnX):
    """Suma po p >= Q0 gornych oszacowan wielkiego sita (bez reszt), min po eps w kazdej komorce."""
    if cs is None: return 0.0
    La, Lb = cs["La"], cs["Lb"]
    lnVb = cs["lnVb_low"]
    best = np.full(len(Lb), np.inf)
    for eps in EPS:
        lnQ2 = np.maximum(math.log(eps) + lnX - Lb, 0.0)
        c = 1 + np.exp(lnQ2 + Lb - lnX) + np.exp(Lb - lnX) + 0.5 * math.exp(-lnX)
        lnD = math.log(eps) + lnX            # Q^2 = eps X/p  <=>  "D" = eps X
        with np.errstate(invalid="ignore", over="ignore"):
            lnT = np.min(-(cs["Sg"] / 2) * (lnD - Lb[None, :]) + cs["G"], axis=0)
        lnT = np.where(lnD > Lb, lnT, np.inf)
        use_T = (lnT < 0) & (np.log1p(-np.exp(np.minimum(lnT, -1e-300))) >= lnVb)
        with np.errstate(divide="ignore", invalid="ignore"):
            lndef = np.where(use_T, lnT - np.log1p(-np.exp(np.minimum(lnT, -1e-300))), -lnVb)
        L = 0.5 * lnQ2
        cidx = np.searchsorted(G.LB, Lb, side="left")
        gvm = G.Flarge(cidx, L)
        with np.errstate(divide="ignore", invalid="ignore"):
            lndef_m = np.where(gvm > 0, np.log(np.maximum(1 - gvm, 1e-300)) - np.log(np.maximum(gvm, 1e-300)), np.inf)
        lndef = np.minimum(lndef, lndef_m)              # ln(1/gv - 1)
        dc = c * np.exp(np.minimum(lndef, 700)) + (c - 1)  # c/gv - 1 = c (1/gv - 1) + (c - 1)
        best = np.minimum(best, dc)
    lnM = E.LN2 + cs["lnratio"] + np.log(best)
    M = np.exp(np.minimum(lnM, 700))
    up1, lo1 = cs["up1"], cs["lo1"]
    dM = M[:-1] - M[1:]
    return float(M[-1] * up1[-1] + np.sum(np.where(dM > 0, dM * up1[1:-1], dM * lo1[1:-1])))

def evaluate_ls(k, lnm_lo, lnm_hi, lnz=None, use_ls=True):
    """Jak explicit_g.evaluate (use_dp=True), z min(Selberg, wielkie sito) w kazdym p."""
    if lnz is None: lnz = (E.LN2 + lnm_hi) / (k + 1)
    lnX = 0.5 * lnm_lo - E.LN8 + math.log1p(-4 * math.exp(-0.5 * lnm_lo))
    iz = int(np.searchsorted(E.qr, math.exp(min(lnz, 700)))) if lnz < E.LQ0 + 1 else E.nq
    if lnz <= E.LQ0:
        je = iz; lnVz_low = E.lnV[iz]
    else:
        je = E.nq; lnVz_low = E.lnV[E.nq] - 2 * (1 + 2.1e-7) * float(E.S1(lnz)[1])
    best = {"S": -math.inf, "theta": None, "z1": None, "lnz": lnz}
    p = E.qr[:je]; lp = E.lnq[:je]
    cs = G.cells_setup_g(lnz)
    if cs is not None: lnVz_low = E.lnV[E.nq] - 2 * (1 + 2.1e-7) * float(cs["up1"][-1])
    if use_ls:
        tLS, eLS = ls_exact(je, lnX, lnVz_low)
        cLS = cells_ls(cs, lnX)
    ths = E.THETAS if lnm_lo < 1000 * E.LN10 else E.THETAS[-3:]
    i1 = np.arange(je + 1)
    legerr = np.exp(np.minimum(i1 * E.LN3 + G.LNH - lnX - lnVz_low, 700))
    for th in ths:
        lnD = th * lnX
        if je > 0:
            lnxi2 = np.maximum(lnD - lp, 0.0); lnxi = 0.5 * lnxi2
            gv = gv_exact(je, lnxi)
            term = (2 / p) * np.exp(E.lnV[:je] - lnVz_low) * (1 / gv - 1)
            lnrem = G.LN3 + np.maximum(0.0, np.min(E.TAU[:, None] * lnxi2[None, :] + E.CR[:, :je], axis=0))
            term = term + np.exp(np.minimum(lnrem - lnX - lnVz_low, 700))
            nls = 0
            if use_ls:
                nls = int(np.sum(tLS < term)); term = np.minimum(term, tLS)
            suf = np.zeros(je + 1); suf[:je] = np.cumsum(term[::-1])[::-1]
        else:
            suf = np.zeros(1); nls = 0
        cdef, clnR = G.cells_part_g(cs, lnD, lnVz_low, lnX)
        csel = cdef + math.exp(min(clnR, 700))
        ctot = min(csel, cLS) if use_ls else csel
        val = 1 - suf - legerr - ctot
        j = int(np.argmax(val))
        if val[j] > best["S"]:
            best.update(S=float(val[j]), theta=float(th), z1=float(E.qr[j]) if j < je else float(math.exp(min(lnz, 700))),
                        cells=float(ctot), cells_ls=bool(use_ls and cLS < csel), n_ls=nls, n_p=int(je - j))
    best.update(lnX=lnX, lnVz_low=float(lnVz_low))
    return best

if __name__ == "__main__":
    if sys.argv[1] == "probe":
        k = int(sys.argv[2])
        for a in sys.argv[3:]:
            a = float(a); t1 = time.time()
            r0 = evaluate_ls(k, a * E.LN10, (a + 0.25) * E.LN10, use_ls=False)
            r1 = evaluate_ls(k, a * E.LN10, (a + 0.25) * E.LN10)
            print("k=%d 10^%g Selberg S=%.4f (th %s) | z wielkim sitem S=%.4f (th %s, p z LS %d/%d, komorki LS %s) %.1fs" %
                  (k, a, r0["S"], r0["theta"], r1["S"], r1["theta"], r1["n_ls"], r1["n_p"], r1["cells_ls"], time.time() - t1), flush=True)
        sys.exit(0)
    if sys.argv[1] == "run":
        k = int(sys.argv[2]); ivs = json.load(open(sys.argv[3]))
        part, npart = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
        rows = []
        for i in range(part, len(ivs), npart):
            a, b = ivs[i]; t1 = time.time()
            r = evaluate_ls(k, a * E.LN10, b * E.LN10)
            rows.append({"i": i, "log10m_lo": a, "log10m_hi": b, **r})
            print(k, i, a, b, "S=%.4f th=%s nls=%d/%d %.1fs" % (r["S"], r["theta"], r["n_ls"], r["n_p"], time.time() - t1), flush=True)
        json.dump({"k": k, "rows": rows}, open(sys.argv[4], "w"), default=float)
