"""E117 (D9): rachunek E116 (explicit_rig.py) w arytmetyce przedzialowej (iv.py).
Kazda wielkosc ma dolne i gorne oszacowanie; na koncu sprawdzam, ze DOLNE oszacowanie S(A,z)/(X V(z)) jest > 0.
Wybory (theta, z1, sigma, tau, komorki) sa dowolnymi liczbami: kazdy wybor daje poprawne oszacowanie, wiec biore
theta z przebiegu float64, a reszte jak w E116. Granice komorek, sigma, tau i theta to dokladne liczby float.
Gdzie E116 wybieral jedno z dwoch oszacowan warunkiem, tu biore minimum obu (oba sa poprawnymi gornymi oszacowaniami).
Uzycie: rig_iv.py k przedzialy.json theta.json wynik.json [czesc liczba_czesci]"""
import json, math, sys, time
import numpy as np
from iv import IV, iv, from_float, iexp, ilog, ilog1p, iexpm1, imin, isum, icumsum, iein, iei, ilogsumexp_hi, dn, up, gam, INF

Q0 = 10 ** 7
ETA = 0.2
DC = 0.002
LQ0 = ilog(10.0 ** 7)                 # przedzial
LQ0f = float(np.log(1e7))             # dokladna liczba float: poczatek komorek (zadna liczba pierwsza nie lezy w poblizu 1e7)
LN2, LN3, LN7, LN8, LN10 = ilog(2.0), ilog(3.0), ilog(7.0), ilog(8.0), ilog(10.0)
# Reszty |r_d| <= 2^nu(d): glowny wyraz to X' = floor(l)/2 (l = sqrt(m)/4); w (m, m + floor(l)] jest floor(l) kolejnych liczb,
# wiec w kazdej klasie mod 2d jest floor(l)/(2d) + e, |e| < 1. X' >= l/2 - 1/2 = X, a reszty dziele przez X V(z) <= X' V(z).
LNH = ilog(1.0)
K = IV(2.0) * (IV(1.0) + IV(2.1e-7))  # -ln(1 - 2/q) <= K/q dla q >= 1e7

t0 = time.time()
s = np.ones(Q0 + 1, bool); s[:2] = False
for i in range(2, int(Q0 ** 0.5) + 1):
    if s[i]: s[i * i::i] = False
qr = np.nonzero(s)[0][1:].astype(float)      # nieparzyste liczby pierwsze < 1e7 (dokladne)
nq = len(qr)
lnq = ilog(qr)
two_q = from_float(2.0 / qr)
lnV = icumsum(ilog1p(-two_q))                # ln prod_{q < p} (1 - 2/q), dlugosc nq + 1
SIG = np.array([0.002, 0.005, 0.01, 0.02, 0.03, 0.05, 0.07, 0.1, 0.15, 0.2, 0.3, 0.5, 1.0])
TAU = np.array([0.0, 0.2, 0.4, 0.6, 0.7, 0.8, 0.85, 0.9, 0.95, 0.98, 1.0])
CGd = [icumsum(ilog1p(two_q * iexpm1(IV(sg) * lnq))) for sg in SIG]
CR = [icumsum(ilog1p(IV(6.0) * iexp(IV(-t) * lnq))) for t in TAU]
SIGF = np.logspace(-6, 0, 121)
CGRID = np.logspace(-3, 2.5, 111)
TAUF = TAU.copy()
EXG = IV(np.array([float(isum(ilog1p(two_q * iexpm1(IV(sg) * lnq))).lo) for sg in SIGF]),
         np.array([float(isum(ilog1p(two_q * iexpm1(IV(sg) * lnq))).hi) for sg in SIGF]))
WEXa = isum(IV(2.0) * lnq / IV(qr))
WEX_hi = float((WEXa * iexp(IV(1e-6) * LQ0)).hi)   # EXG(sigma) <= WEX sigma dla sigma <= 1e-6
EXR = [isum(ilog1p(IV(6.0) * iexp(IV(-t) * lnq))) for t in TAUF]
EXR_lo = np.array([float(e.lo) for e in EXR]); EXR_hi = np.array([float(e.hi) for e in EXR])
print("przygotowanie %.1f s, nq = %d" % (time.time() - t0, nq), file=sys.stderr, flush=True)

def EXG_up(sg):
    """Gorne oszacowanie sum_{q<Q0} ln(1 + (2/q)(q^sigma - 1)) (rosnace w sigma): wartosc w nastepnym punkcie siatki."""
    sg = np.asarray(sg, float)
    idx = np.searchsorted(SIGF, sg, side="left")
    out = np.where(idx < len(SIGF), EXG.hi[np.minimum(idx, len(SIGF) - 1)], INF)
    return np.where(sg <= SIGF[0], up(WEX_hi * sg * (1 + 4e-16)), out)

# Ein w punktach siatki c (i c/2) poszerzonych o kilka ulp: Sb = fl(c/Lb), wiec Sb*Lb lezy w [c(1-4u), c(1+4u)]
def _ein_at(vals):
    return iein(IV(dn(vals * (1 - 8e-16)), up(vals * (1 + 8e-16))))
EIN_C = _ein_at(CGRID)
EIN_C2 = _ein_at(CGRID / 2)

def err_hi(I_hi, eh_x_hi, eh_0_hi, A_hi, LQ0sq_lo):
    return up(eh_x_hi + eh_0_hi + 0.2 * A_hi / LQ0sq_lo * I_hi * (1 + 1e-15))

def SR_up(Lb, ta):
    """Gorne oszacowanie sum_{Q0 < q < b} q^(-tau), Lb = ln b (wektor), ta (nt, 1)."""
    out = np.empty((len(ta), len(Lb)))
    LQ0sq = (LQ0 * LQ0).lo
    for i, t in enumerate(ta[:, 0]):
        if t >= 1:
            I = ilog(IV(Lb)) - ilog(LQ0)
            A_hi = float((IV(t) + IV(1.0) / LQ0).hi)
            ehx = (IV(ETA) * iexp((IV(1.0) - IV(t)) * IV(Lb)) / (IV(Lb) * IV(Lb) * IV(Lb))).hi
            eh0 = (IV(ETA) * iexp((IV(1.0) - IV(t)) * LQ0) / (LQ0 * LQ0 * LQ0)).hi
            out[i] = up(I.hi + err_hi(I.hi, ehx, eh0, A_hi, LQ0sq))
            continue
        a = (IV(1.0) - IV(t)) * IV(Lb)
        big = a.hi > 700
        aa = IV(np.minimum(a.lo, 700), np.minimum(a.hi, 700))
        Ia = iei(aa) - iei((IV(1.0) - IV(t)) * LQ0)
        A_hi = float((IV(t) + IV(1.0) / LQ0).hi)
        ehx = (IV(ETA) * iexp(aa) / (IV(Lb) * IV(Lb) * IV(Lb))).hi
        eh0 = (IV(ETA) * iexp((IV(1.0) - IV(t)) * LQ0) / (LQ0 * LQ0 * LQ0)).hi
        val = up(Ia.hi + err_hi(Ia.hi, ehx, eh0, A_hi, LQ0sq))
        out[i] = np.where(big, INF, val)
    return out

def lncnt_up(L):
    """ln gornego oszacowania pi(x) - pi(Q0), x = e^L; dla L > 600 po prostu L (pi(x) <= x)."""
    L = np.asarray(L, float); Lc = np.minimum(L, 600.0)
    I = iei(IV(Lc)) - iei(LQ0)
    ehx = (IV(ETA) * iexp(IV(Lc)) / (IV(Lc) * IV(Lc) * IV(Lc))).hi
    eh0 = (IV(ETA) * IV(1e7) / (LQ0 * LQ0 * LQ0)).hi
    A_hi = float((IV(1.0) / LQ0).hi)
    tot = up(I.hi + err_hi(I.hi, ehx, eh0, A_hi, (LQ0 * LQ0).lo))
    return np.where(L > 600, L, ilog(IV(tot)).hi)

def cnt_lo(L):
    L = np.asarray(L, float); Lc = np.minimum(L, 600.0)
    I = iei(IV(Lc)) - iei(LQ0)
    ehx = (IV(ETA) * iexp(IV(Lc)) / (IV(Lc) * IV(Lc) * IV(Lc))).hi
    eh0 = (IV(ETA) * IV(1e7) / (LQ0 * LQ0 * LQ0)).hi
    A_hi = float((IV(1.0) / LQ0).hi)
    e = err_hi(I.hi, ehx, eh0, A_hi, (LQ0 * LQ0).lo)
    return np.where(L > LQ0f + 1e-9, np.maximum(dn(I.lo - e), 0.0), 0.0)

def cells_setup(lnz):
    """lnz: dokladna liczba float (gorne oszacowanie ln z). Komorki jak w E116."""
    if lnz <= LQ0f: return None
    Lc = max(LQ0f, lnz / 100)
    n1 = int(math.ceil(math.log(Lc / LQ0f) / math.log1p(0.05))) if Lc > LQ0f else 0
    low = LQ0f * 1.05 ** np.arange(n1); low = low[low < Lc]
    n2 = int(math.ceil(math.log(lnz / Lc) / math.log1p(DC)))
    high = Lc * (1 + DC) ** np.arange(n2 + 1); high = high[high < lnz]
    Ls = np.concatenate([low, high, [lnz]])
    Ls[0] = LQ0f
    LsI = IV(Ls)
    I1 = ilog(LsI) - ilog(LQ0)
    A1 = IV(1.0) + IV(1.0) / LQ0
    dI1 = IV(I1.lo[1:], I1.hi[1:]) - IV(I1.lo[:-1], I1.hi[:-1])
    steps = IV(0.2) * A1 * dI1 / (IV(Ls[:-1]) * IV(Ls[:-1]))
    Eint1 = icumsum(steps)
    e1 = IV(ETA) / (LsI * LsI * LsI) + IV(ETA) / (LQ0 * LQ0 * LQ0) + Eint1
    lo1 = dn(I1.lo - e1.hi); up1 = up(I1.hi + e1.hi)
    lo1[0] = 0.0; up1[0] = 0.0
    La, Lb = Ls[:-1], Ls[1:]
    lnratio = (K * (IV(up1[-1]) - IV(lo1[:-1]))).hi
    lnVb_low = (IV(lnV.lo[nq]) - K * IV(up1[1:])).lo
    # (a) sigma ze stalej siatki SIGF
    nS = len(SIGF)
    Ga = np.full((nS, len(Lb)), INF); Sa = np.broadcast_to(SIGF[:, None], (nS, len(Lb)))
    for i, sg in enumerate(SIGF):
        args = IV(sg) * LsI
        ok = args.hi <= 700
        if not ok[1]: continue
        m = int(np.max(np.nonzero(ok)[0])) + 1          # args rosna z L
        E0 = iein(IV(sg) * LQ0)
        IG = iein(args[:m]) - E0
        dIG = IV(IG.lo[1:], IG.hi[1:]) - IV(IG.lo[:-1], IG.hi[:-1])
        dIG = IV(np.maximum(dIG.lo, 0.0), dIG.hi)
        A = IV(1.0) + IV(sg) + IV(1.0) / LQ0
        EintG = icumsum(IV(0.2) * A * dIG / (IV(Ls[:m - 1]) * IV(Ls[:m - 1])))
        eG = (IV(ETA) * iexpm1(args[:m]) / (LsI[:m] * LsI[:m] * LsI[:m]) + IV(ETA) * iexpm1(IV(sg) * LQ0) / (LQ0 * LQ0 * LQ0) + EintG)
        SGa = up(IG.hi + eG.hi)[1:]
        Ga[i, :m - 1] = up(EXG.hi[i] + 2 * SGa * (1 + 1e-15))
    # (b) sigma = c/ln b (liczba float), Ein w punktach siatki c, c/2 poszerzonych
    Sb = CGRID[:, None] / Lb[None, :]
    SbI = IV(Sb)
    LbI = IV(np.broadcast_to(Lb[None, :], Sb.shape))
    E0b = iein(SbI * LQ0)
    Ein_b_hi = np.broadcast_to(EIN_C.hi[:, None], Sb.shape)
    Lh = np.maximum(Lb / 2, LQ0f)
    half = (Lb / 2 >= LQ0f)[None, :]
    # Ein(Sb*Lh): przy Lh = Lb/2 argument to c/2 (z dokladnoscia kilku ulp), inaczej liczony wprost
    direct = ~half[0]
    EinH_lo = np.broadcast_to(EIN_C2.lo[:, None], Sb.shape).copy()
    if np.any(direct):
        Ed = iein(SbI[:, direct] * IV(np.broadcast_to(Lh[direct][None, :], (len(CGRID), int(direct.sum())))))
        EinH_lo[:, direct] = Ed.lo
    LhI = IV(np.broadcast_to(Lh[None, :], Sb.shape))
    IGb_hi = up(Ein_b_hi - E0b.lo)
    IGh_hi = up(np.where(half, np.broadcast_to(EIN_C2.hi[:, None], Sb.shape), Ein_b_hi) - E0b.lo)  # Ein(Sb Lh) <= Ein(Sb Lb)
    if np.any(direct):
        IGh_hi[:, direct] = up(Ed.hi - E0b.lo[:, direct])
    A = IV(1.0) + SbI + IV(1.0) / LQ0
    Eint = IV(0.2) * A * (IV(IGh_hi) / (LQ0 * LQ0) + IV(np.maximum(up(Ein_b_hi - EinH_lo), 0.0)) / (LhI * LhI))
    SGb = IV(IGb_hi) + IV(ETA) * iexpm1(IV(np.minimum(CGRID * (1 + 8e-16), 700))[:, None] * IV(np.ones_like(Lb))[None, :]) / (LbI * LbI * LbI) \
          + IV(ETA) * iexpm1(SbI * LQ0) / (LQ0 * LQ0 * LQ0) + Eint
    Gb = up(EXG_up(Sb) + 2 * SGb.hi * (1 + 1e-15))
    Gb = np.where(CGRID[:, None] > 700, INF, Gb)
    Sg = np.vstack([Sa, Sb]); G = np.vstack([Ga, Gb])
    SR = SR_up(Lb, TAUF[1:, None])
    lc_up = lncnt_up(Lb)
    with np.errstate(over="ignore"):
        cnt = up(iexp(IV(np.minimum(lc_up, 700))).hi - cnt_lo(La))
    lncnt = np.where(Lb > 600, Lb, ilog(IV(np.maximum(cnt, 1e-300))).hi)
    tau0 = (IV(EXR_hi[0]) + LN7 * iexp(IV(np.minimum(lc_up, 700)))).hi
    tau0 = np.where(lc_up > 700, INF, tau0)
    return dict(La=La, Lb=Lb, lo1=lo1, up1=up1, lnratio=lnratio, lnVb_low=lnVb_low, G=G, Sg=Sg, SR=SR, lncnt=lncnt, tau0=tau0)

def cells_part(cs, lnD, lnVz_low, lnX_lo):
    """lnD: przedzial; zwraca gorne oszacowania (suma deficytu w komorkach, ln reszt / (X V(z)))."""
    if cs is None: return 0.0, -INF
    La, Lb = cs["La"], cs["Lb"]
    nfam = cs["Sg"].shape[0]
    # ln T <= -(sigma/2)(ln D - ln b) + G, ln D >= lnD.lo
    gap = IV(lnD.lo) - IV(Lb)                          # (n,)
    with np.errstate(invalid="ignore", over="ignore"):
        prod = IV(cs["Sg"] / 2) * IV(np.broadcast_to(gap.lo[None, :], cs["Sg"].shape))   # sigma/2 dokladne? nie: Sg/2 dokladne (dzielenie przez 2)
        lnT_all = up(-prod.lo + cs["G"])
    lnT = np.min(lnT_all, axis=0)
    lnT = np.where(gap.lo > 0, lnT, INF)
    # ln(1/(G V) - 1) <= min( ln(T/(1-T)) gdy T < 1 , -ln V(b) )
    T = iexp(IV(lnT))
    with np.errstate(divide="ignore", invalid="ignore"):
        ratio = np.where(T.hi < 1, up(T.hi / dn(1 - T.hi)), INF)
        lnrat = np.where(T.hi < 1, ilog(IV(np.maximum(ratio, 1e-320))).hi, INF)
        lnrat = np.where(T.hi <= 0, -INF, lnrat)
    lndef = np.minimum(lnrat, -cs["lnVb_low"])
    lnM = (LN2 + IV(cs["lnratio"]) + IV(lndef)).hi
    M = iexp(IV(np.minimum(lnM, 700))).hi            # dokladne liczby float >= max w komorce
    M = np.where(lnM > 700, INF, M)
    up1, lo1 = cs["up1"], cs["lo1"]
    S = IV(lo1[1:-1], up1[1:-1])
    dM = IV(M[:-1]) - IV(M[1:])
    terms = dM * S
    tot_hi = float(up((IV(M[-1]) * IV(up1[-1])).hi + isum(terms).hi))
    # reszty
    lnY_hi = (IV(lnD.hi) - IV(La)).hi
    cand_t = (IV(TAUF[1:, None]) * IV(lnY_hi[None, :]) + IV(EXR_hi[1:, None]) + IV(6.0) * IV(cs["SR"])).hi
    cand = np.vstack([cs["tau0"][None, :], cand_t])
    lnrem = (LN2 + IV(np.maximum(0.0, np.min(cand, axis=0)))).hi
    lnR = ilogsumexp_hi(up(lnrem + cs["lncnt"]))
    lnR = (IV(lnR) - IV(lnX_lo) - IV(lnVz_low)).hi
    return tot_hi, lnR

def evaluate(k, a, b, th):
    """Dolne oszacowanie S(A,z)/(X V(z)) dla m w [10^a, 10^b] przy danym theta."""
    lnm_lo = IV(a) * LN10; lnm_hi = IV(b) * LN10
    lnz = ((LN2 + lnm_hi) / IV(float(k + 1))).hi       # sito do z = e^lnz >= (2 m_hi)^(1/(k+1))
    lnX = (IV(0.5) * lnm_lo - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * lnm_lo))).lo
    if lnz <= LQ0f:
        je = int(np.sum(lnq.lo < lnz))                  # wszystkie liczby pierwsze < z (i ewentualnie kilka wiecej)
        lnVz_low = float(lnV.lo[je])
    else:
        je = nq; lnVz_low = None
    cs = cells_setup(lnz)
    if cs is not None:
        lnVz_low = float((IV(lnV.lo[nq]) - K * IV(cs["up1"][-1])).lo)
    lnD = IV(th) * IV(lnX)
    if je > 0:
        lp = lnq[:je]
        lnxi_lo = np.maximum(dn(lnD.lo - lp.hi), 0.0) * 0.5          # mnozenie przez 0,5 dokladne
        lnxi2_hi = np.maximum(up(lnD.hi - lp.lo), 0.0)
        lnT = np.full(je, INF)
        for i, sg in enumerate(SIG):
            v = up((IV(-sg) * IV(lnxi_lo)).hi + CGd[i].hi[:je])
            lnT = np.minimum(lnT, v)
        T = iexp(IV(np.minimum(lnT, 50.0)))
        V = iexp(lnV[:je])
        d1 = (IV(1.0) / V - IV(1.0)).hi                                  # 1/V(p) - 1
        with np.errstate(divide="ignore", invalid="ignore"):
            d2 = np.where(T.hi < 1, up(T.hi / dn(1 - T.hi)), INF)        # T/(1-T)
        dfc = np.minimum(d1, d2)
        fac = iexp(IV(lnV.hi[:je]) - IV(lnVz_low)).hi
        term = (IV(two_q.hi[:je]) * IV(fac) * IV(dfc)).hi
        lnrem = np.full(je, INF)
        for i, t in enumerate(TAU):
            v = up((IV(t) * IV(lnxi2_hi)).hi + CR[i].hi[:je])
            lnrem = np.minimum(lnrem, v)
        lnrem = (LN2 + IV(np.maximum(0.0, lnrem))).hi
        rem = iexp(IV(np.minimum((IV(lnrem) - IV(lnX) - IV(lnVz_low)).hi, 700))).hi
        term = up(term + rem)
        # sumy od konca (wyrazy dodatnie): suf[j] = sum_{i >= j} term[i]
        rc = np.cumsum(term[::-1])[::-1]
        g = 2 * gam(je)
        suf = np.concatenate([up(rc * (1 + g)), [0.0]])
    else:
        suf = np.zeros(1)
    cdef, clnR = cells_part(cs, lnD, lnVz_low, lnX)
    i1 = np.arange(je + 1, dtype=float)
    leg = iexp(IV(np.minimum((IV(i1) * LN3 - IV(lnX) - IV(lnVz_low)).hi, 700))).hi
    remc = float(iexp(IV(min(clnR, 700.0))).hi) if np.isfinite(clnR) else (0.0 if clnR < 0 else INF)
    val = dn(dn(dn(dn(1.0 - suf) - leg) - cdef) - remc)
    j = int(np.argmax(val))
    return {"S_lo": float(val[j]), "z1": float(qr[j]) if j < je else None, "theta": th, "lnz": float(lnz), "cells_deficit_hi": float(cdef)}

if __name__ == "__main__":
    k = int(sys.argv[1]); ivs = json.load(open(sys.argv[2])); ths = json.load(open(sys.argv[3]))
    part, nparts = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
    rows = []
    for idx in range(part, len(ivs), nparts):
        a, b = ivs[idx]; th = ths[idx]
        t1 = time.time()
        r = evaluate(k, a, b, th)
        rows.append({"i": idx, "log10m_lo": a, "log10m_hi": b, **r})
        print(k, idx, a, b, "S_lo=%.6f th=%s %.1fs" % (r["S_lo"], th, time.time() - t1), flush=True)
    json.dump({"k": k, "rows": rows}, open(sys.argv[4], "w"))
