"""E121 (D8): rachunek E116 (explicit_rig.py) z dokladniejszym dolnym oszacowaniem G_p V(p) zamiast samego Rankina.
G_p(xi) V(p) = P(sum_{q<p} B_q ln q < ln xi), B_q ~ Bernoulli(2/q) niezalezne (dp_g.py). Biore
  G_p V(p) >= max( V(p), 1 - T_p (Rankin, jak E116), F_c(ln xi_p) ),
F_c = dystrybuanta z dp_g.py w najblizszym punkcie kontrolnym c >= p (dolne oszacowanie). Dla p > Q0 (komorki):
  G_p V(p) >= max_t F_Q0(ln xi - t) * (1 - T_duze(t)),  T_duze(t) = min_sigma e^(-sigma t) prod_{Q0<=q<p} (1 + (2/q)(q^sigma - 1))
(niezaleznosc czesci q < Q0 i q >= Q0; P(S_duze >= t) <= T_duze(t) z nierownosci Markowa), iloczyn jak w E116 (Dusart).
Reszty |r_d| <= 2^nu(d) jak w E116 (glowny wyraz X' = floor(l)/2 >= X). Float64 jak E116.
Dla p > Q0 zamiast Markowa: S_duze dominowane rozkladem zlozonym Poissona po komorkach (patrz _build_large).
Uzycie: explicit_g.py k przedzialy.json wynik.json [czesc nczesci]"""
import json, math, os, sys, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "e116_cloud"))
import explicit_rig as E

LNH = 0.0; LN3 = math.log(2.0)   # reszty |r_d| <= 2^nu(d) (X' = floor(l)/2, patrz e117_cloud/rig_iv.py); nazwa LN3 historyczna
DP = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "results", "tnm", "e121", "cloud", "dp_g.npz"))
CPS = DP["cps"]; CDF = DP["cdf"]; H = float(DP["H"]); NB = CDF.shape[1]
CIDX = np.searchsorted(CPS, E.qr.astype(np.int64), side="left")    # punkt kontrolny c >= p dla kazdej liczby pierwszej p < Q0
FQ0 = CDF[-1]                                                         # stan po wszystkich q < Q0

def Fval(row_idx, L):
    """Dolne oszacowanie P(S < L) z dystrybuanty w punkcie kontrolnym row_idx (wektorowo)."""
    k = np.ceil(np.asarray(L, float) / H - 1e-12).astype(np.int64) - 1
    k = np.minimum(k, NB - 1)
    v = CDF[row_idx, np.maximum(k, 0)]
    return np.where(k < 0, 0.0, np.maximum(v, 0.0))

def FQ0val(L):
    k = np.ceil(np.asarray(L, float) / H - 1e-12).astype(np.int64) - 1
    k = np.minimum(k, NB - 1)
    return np.where(k < 0, 0.0, np.maximum(FQ0[np.maximum(k, 0)], 0.0))

# --- liczby pierwsze q >= Q0: dominacja stochastyczna rozkladem zlozonym Poissona ---
# Komorka [B_{c-1}, B_c) w ln q: sum_{q w komorce} B_q ln q <= B_c * N_c, N_c <=_st Poisson(lam_c) (Bernoulli(x) <=_st
# Poisson(-ln(1-x)), niezaleznosc), lam_c <= (2 + 4/Q0) (P(B_c) - P(B_{c-1})), P = sum_{Q0<q<=x} 1/q z Dusartem (p_bounds).
# Stan c: rozklad S_male (q < Q0, z dp_g) + sum_{c' <= c} B_c' N_c' na siatce H do LG; dystrybuanta w B_c jest dolnym
# oszacowaniem P(sum_{q < p} B_q ln q < L) dla kazdego p <= e^{B_c}.
LG = float(os.environ.get("E121_LG", 620.0)); RC = float(os.environ.get("E121_RC", 1.02)); BMAX = float(os.environ.get("E121_BMAX", 200.0))   # E122 podnosi oba
# E136: E121_TELE=1 liczy lam_c z bledem Abela tylko na koncach komorki (a, b]: sum_{a<q<=b} 1/q = ln(ln b/ln a) +- [E(b)h(b) + E(a)h(a)
# + 0.2 A int_a^b h/ln^2 t], E(x) = 0.2 x/ln^2 x (Dusart), zamiast up1[c] - lo1[c-1], ktore liczy blad od Q0 w kazdej komorce osobno.
TELE = os.environ.get("E121_TELE", "0") == "1"
def _build_large():
    NBL = int(math.ceil(LG / H)) + 1
    pmf = np.zeros(NBL)
    c0 = FQ0 + 1e-9
    pmf[:NB] = np.maximum(np.diff(np.concatenate([[0.0], c0])), 0.0)
    nb = int(math.ceil(math.log(BMAX / E.LQ0) / math.log(RC)))
    B = E.LQ0 * RC ** np.arange(nb + 1)
    I1 = np.log(B) - math.log(E.LQ0); A1 = 1 + 1 / E.LQ0
    Eint1 = np.concatenate([[0.0], np.cumsum(0.2 * A1 * np.diff(I1) / B[:-1] ** 2)])
    e1 = E.ETA / B ** 3 + E.ETA / E.LQ0 ** 3 + Eint1
    lo1, up1 = np.maximum(I1 - e1, 0.0), I1 + e1; lo1[0] = up1[0] = 0.0
    cdfs = np.empty((nb, NBL)); lams = []
    for c in range(1, nb + 1):
        if TELE:
            lam = (2 + 4 / E.Q0) * (I1[c] - I1[c - 1] + E.ETA / B[c] ** 3 + E.ETA / B[c - 1] ** 3 + Eint1[c] - Eint1[c - 1])
        else:
            lam = (2 + 4 / E.Q0) * (up1[c] - lo1[c - 1])
        lams.append(lam)
        v = int(math.ceil(B[c] / H + 1e-9))
        new = math.exp(-lam) * pmf
        pk = math.exp(-lam); k = 0; acc = pk
        while True:
            k += 1; pk *= lam / k; acc += pk
            if k * v >= NBL or pk < 1e-18: break
            new[k * v:] += pk * pmf[:NBL - k * v]
        pmf = new
        cdfs[c - 1] = np.cumsum(pmf) - 1e-9
    return B[1:], cdfs, np.array(lams)
LB, LCDF, LLAM = _build_large()
NBL = LCDF.shape[1]

def Flarge(cidx, L):
    k = np.ceil(np.asarray(L, float) / H - 1e-12).astype(np.int64) - 1
    k = np.minimum(k, NBL - 1)
    v = LCDF[np.minimum(cidx, len(LB) - 1), np.maximum(k, 0)]
    return np.where((k < 0) | (cidx >= len(LB)), 0.0, np.maximum(v, 0.0))

def cells_setup_g(lnz):
    cs = E.cells_setup(lnz)
    if cs is None: return None
    # 2 * SG (rodzina a, sigma z SIGF) w prawych koncach komorek, jak w E.cells_setup
    Ls = np.concatenate([cs["La"][:1], cs["Lb"]])
    sg = E.SIGF[:, None]
    with np.errstate(invalid="ignore", over="ignore"):
        IG = E.Ein(sg * Ls[None, :]) - E.Ein(sg * E.LQ0)
        fin = np.isfinite(IG)
        dIG = np.diff(np.where(fin, IG, 0.0), axis=1)
        EintG = np.concatenate([np.zeros((len(E.SIGF), 1)), np.cumsum(0.2 * (1 + sg + 1 / E.LQ0) * dIG / Ls[None, :-1] ** 2, axis=1)], axis=1)
        eG = E.ETA * np.expm1(np.minimum(sg * Ls[None, :], 700)) / Ls[None, :] ** 3 + E.ETA * np.expm1(sg * E.LQ0) / E.LQ0 ** 3 + EintG
        SGa = np.where(fin, IG + eG, np.inf)[:, 1:]
    cs["G2a"] = 2 * SGa
    return cs

UGRID = np.linspace(0.0, 1.0, 81)

def cells_part_g(cs, lnD, lnVz_low, lnX):
    if cs is None: return 0.0, -np.inf
    La, Lb = cs["La"], cs["Lb"]
    with np.errstate(invalid="ignore", over="ignore"):
        lnT = np.min(-(cs["Sg"] / 2) * (lnD - Lb[None, :]) + cs["G"], axis=0)
    lnT = np.where(lnD > Lb, lnT, np.inf)
    lnVb = cs["lnVb_low"]
    use_T = (lnT < 0) & (np.log1p(-np.exp(np.minimum(lnT, -1e-300))) >= lnVb)
    with np.errstate(divide="ignore", invalid="ignore"):
        lndef = np.where(use_T, lnT - np.log1p(-np.exp(np.minimum(lnT, -1e-300))), -lnVb)
    # rozklad zlozony Poissona dla q >= Q0 (stan w pierwszej granicy B_c >= Lb)
    L = np.maximum(0.5 * (lnD - Lb), 0.0)
    cidx = np.searchsorted(LB, Lb, side="left")
    gvm = Flarge(cidx, L)
    with np.errstate(divide="ignore", invalid="ignore"):
        lndef_m = np.where(gvm > 0, np.log(np.maximum(1 - gvm, 1e-300)) - np.log(np.maximum(gvm, 1e-300)), np.inf)
    lndef = np.minimum(lndef, lndef_m)
    lnM = E.LN2 + cs["lnratio"] + lndef
    M = np.exp(np.minimum(lnM, 700))
    up1, lo1 = cs["up1"], cs["lo1"]
    dM = M[:-1] - M[1:]
    tot = M[-1] * up1[-1] + float(np.sum(np.where(dM > 0, dM * up1[1:-1], dM * lo1[1:-1])))
    lnY = lnD - La
    cand = np.vstack([cs["tau0"][None, :], E.TAUF[1:, None] * lnY[None, :] + E.EXR[1:, None] + 6 * cs["SR"]])
    lnrem = LN3 + np.maximum(0.0, np.min(cand, axis=0))
    lnR = float(np.logaddexp.reduce(lnrem + cs["lncnt"])) - lnX - lnVz_low
    return tot, lnR

def evaluate(k, lnm_lo, lnm_hi, use_dp=True, lnz=None):
    """lnz podane (E122): dowolne z zamiast (2 m_hi)^(1/(k+1))."""
    if lnz is None: lnz = (E.LN2 + lnm_hi) / (k + 1)
    lnX = 0.5 * lnm_lo - E.LN8 + math.log1p(-4 * math.exp(-0.5 * lnm_lo))
    iz = int(np.searchsorted(E.qr, math.exp(min(lnz, 700)))) if lnz < E.LQ0 + 1 else E.nq
    if lnz <= E.LQ0:
        je = iz; lnVz_low = E.lnV[iz]
    else:
        je = E.nq; lnVz_low = E.lnV[E.nq] - 2 * (1 + 2.1e-7) * float(E.S1(lnz)[1])
    leg0 = 1 - math.exp(min(700, je * E.LN3 + LNH - lnX - lnVz_low)) if lnz <= E.LQ0 else -math.inf
    best = {"L": leg0, "S": -math.inf, "theta": None, "z1": None, "lnz": lnz}
    p = E.qr[:je]; lp = E.lnq[:je]
    cs = cells_setup_g(lnz) if use_dp else E.cells_setup(lnz)
    if cs is not None: lnVz_low = E.lnV[E.nq] - 2 * (1 + 2.1e-7) * float(cs["up1"][-1])
    ths = E.THETAS if lnm_lo < 1000 * E.LN10 else E.THETAS[-3:]
    for th in ths:
        lnD = th * lnX
        if je > 0:
            lnxi2 = np.maximum(lnD - lp, 0.0); lnxi = 0.5 * lnxi2
            lnT = np.min(-E.SIG[:, None] * lnxi[None, :] + E.CGd[:, :je], axis=0)
            T = np.exp(np.minimum(lnT, 50.0))
            Vp = np.exp(E.lnV[:je])
            gv = np.where(T < 1, np.maximum(Vp, 1 - T), Vp)
            if use_dp: gv = np.maximum(gv, Fval(CIDX[:je], lnxi))
            term = (2 / p) * np.exp(E.lnV[:je] - lnVz_low) * (1 / gv - 1)
            lnrem = LN3 + np.maximum(0.0, np.min(E.TAU[:, None] * lnxi2[None, :] + E.CR[:, :je], axis=0))
            term = term + np.exp(np.minimum(lnrem - lnX - lnVz_low, 700))
            suf = np.zeros(je + 1); suf[:je] = np.cumsum(term[::-1])[::-1]
        else:
            suf = np.zeros(1)
        cdef, clnR = cells_part_g(cs, lnD, lnVz_low, lnX) if use_dp else E.cells_part(cs, lnD, lnVz_low, lnX)
        if not use_dp: clnR = clnR + LNH
        i1 = np.arange(je + 1)
        legerr = np.exp(np.minimum(i1 * E.LN3 + LNH - lnX - lnVz_low, 700))
        val = 1 - suf - legerr - cdef - math.exp(min(clnR, 700))
        j = int(np.argmax(val))
        if val[j] > best["S"]:
            best.update(S=float(val[j]), theta=float(th), z1=float(E.qr[j]) if j < je else float(math.exp(min(lnz, 700))),
                        cells_deficit=float(cdef))
    best.update(lnX=lnX, lnVz_low=float(lnVz_low))
    return best

if __name__ == "__main__":
    k = int(sys.argv[1]); ivs = json.load(open(sys.argv[2]))
    part, nparts = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
    rows = []
    for idx in range(part, len(ivs), nparts):
        a, b = ivs[idx]
        t1 = time.time()
        r = evaluate(k, a * E.LN10, b * E.LN10)
        rows.append({"i": idx, "log10m_lo": a, "log10m_hi": b, **r})
        print(k, idx, a, b, "S=%.4f th=%s z1=%s %.1fs" % (r["S"], r["theta"], r["z1"], time.time() - t1), flush=True)
    json.dump({"k": k, "rows": rows}, open(sys.argv[3], "w"))
