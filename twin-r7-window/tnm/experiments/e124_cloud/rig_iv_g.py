"""E124 (D12): regula (k,k) z E121 (dokladne G z programu dynamicznego) w arytmetyce przedzialowej E117.
Rachunek jak e117_cloud/rig_iv.py; do 1/(G V) - 1 dochodzi trzecie oszacowanie 1/F - 1, gdzie F to dystrybuanta z dp_g.py
(q < 1e7) albo zlozonego Poissona z explicit_g.py (q >= 1e7) pomniejszona o MARG = 1e-8. Uzasadnienie marginesu:
DP to kombinacje wypukle liczb dodatnich, ok. 3e6 zaokraglen na wpis, blad wzgledny < 4e-10; 2/q zaokraglone do
najblizszej: zmiana rozkladu w normie TV < 2e-15; lambda komorek z wzorow float: zmiana < 1e-11; dp_g i explicit_g
odejmuja juz 1e-9. Reszta jak E117 (przedzialy, theta z przebiegu float64 E121).
Uzycie: rig_iv_g.py k przedzialy.json theta.json wynik.json [czesc n]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e117_cloud")); sys.path.insert(0, os.path.join(HERE, "..", "e121_cloud"))
from rig_iv import *            # IV, dn, up, lnV, CGd, ... oraz cells_setup
import explicit_g as G
MARG = 1e-8

def cells_part_g(cs, lnD, lnVz_low, lnX_lo):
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
    # E124: rozklad zlozony Poissona dla q >= Q0 (E121), dolne oszacowanie dystrybuanty z marginesem MARG
    Lg = np.maximum(0.5 * dn(lnD.lo - Lb), 0.0)
    cidx = np.searchsorted(G.LB, Lb, side="left")
    gvm = G.Flarge(cidx, Lg) - MARG
    with np.errstate(divide="ignore", invalid="ignore"):
        lnm_ = np.where(gvm > 0, ilog(IV(np.maximum(up(1.0 - gvm), 1e-300)) / IV(np.maximum(gvm, 1e-300))).hi, INF)
    lndef = np.minimum(lndef, lnm_)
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

def evaluate_g(k, a, b, th):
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
        Fl = G.Fval(G.CIDX[:je], lnxi_lo) - MARG                         # E124: program dynamiczny, dolne oszacowanie G V(p)
        with np.errstate(divide="ignore", invalid="ignore"):
            d3 = np.where(Fl > 0, (IV(1.0) / IV(np.maximum(Fl, 1e-300)) - IV(1.0)).hi, INF)
        dfc = np.minimum(np.minimum(d1, d2), d3)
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
    cdef, clnR = cells_part_g(cs, lnD, lnVz_low, lnX)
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
    for i in range(part, len(ivs), nparts):
        a, b = ivs[i]; t1 = time.time()
        r = evaluate_g(k, a, b, ths[i])
        rows.append({"i": i, "log10m_lo": a, "log10m_hi": b, **r})
        print(k, i, a, b, "S_lo=%.6f th=%s %.1fs" % (r["S_lo"], r["theta"], time.time() - t1), flush=True)
    json.dump({"k": k, "rows": rows}, open(sys.argv[4], "w"))
