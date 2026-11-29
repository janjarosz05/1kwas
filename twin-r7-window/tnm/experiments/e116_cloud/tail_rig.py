"""E116: ogon m -> infinity. Jedno oszacowanie wazne naraz dla wszystkich m z ln z >= L* (z = (2m)^(1/(k+1))),
dla kazdego m osobno (X = X(m), z = z(m)), w zmiennych skalowanych t = ln p/ln z.
Kazdy wyraz zalezny od ln z zastepuje jego najgorsza wartoscia na [L*, infinity):
  * rho(m) = ln X/ln z rosnie z m, wiec ln D/ln p >= theta rho*/t, rho* = rho(m*);
  * bledy sum po liczbach pierwszych (Dusart: |theta(x) - x| < 0.2 x/ln^2 x) maja ograniczenie niezalezne od z:
    |S(x) - ln(ln x/ln Q0)| <= e_S = 0.2/ln^3(x_min) + 0.2/ln^3 Q0 + 0.1 (1 + 1/ln Q0)/ln^2 Q0, S(x) = sum_{Q0<q<=x} 1/q;
  * Rankin w komorce [t_j, t_j+1] z sigma = c/ln b: ln T <= -(c/2)(theta rho*/t_j+1 - 1) + 2 Ein(c) + EXG(c/ln b)
    + 2 (bledy), z EXG i bledami ograniczonymi przez ich wartosc przy najmniejszym ln b = t_j+1 L*;
  * suma deficytu po drobnych komorkach (t >= t0) wzorem Abela, blad <= e_S (|M_0| + |M_n-1| + sum |M_j - M_j+1|);
  * male t (Q0 <= p < z^t0, komorki co 5%) i p < Q0 (dokladnie) oraz reszty Selberga i Legendre: wyrazy maleja z ln z
    dla ln z >= L*, wiec ich wartosc przy L* jest ograniczeniem.
Uzycie: tail_rig.py k theta L* wynik.json"""
import json, math, sys
import numpy as np
sys.argv_saved = list(sys.argv)
from explicit_rig import (Q0, LQ0, ETA, LN2, LN8, LN3, qr, lnq, nq, lnV, CGd, SIG, EXG, SIGF, EXR, TAUF, Ein)

W = float(np.sum(2 * lnq / qr))
CG = np.logspace(-3, 2.5, 221)
K = 2 * (1 + 2.1e-7)

def EXG_up(sg):          # monotonicznosc w sigma: wartosc w nastepnym punkcie siatki; ponizej siatki liniowo
    sg = np.asarray(sg, float)
    idx = np.searchsorted(SIGF, sg)
    out = np.where(idx < len(SIGF), EXG[np.minimum(idx, len(SIGF) - 1)], np.inf)
    return np.where(sg <= SIGF[0], W * sg * math.exp(SIGF[0] * LQ0), out)

def lnT_bound(c, t_hi, Lb_min, thrho):
    """Gorne oszacowanie ln T dla p w komorce z t <= t_hi, ln p = Lb >= Lb_min, sigma = c/Lb."""
    sg_max = c / Lb_min
    Lh = max(Lb_min / 2, LQ0)
    err = (ETA * np.expm1(np.minimum(c, 700)) / Lb_min ** 3 + ETA * np.expm1(sg_max * LQ0) / LQ0 ** 3
           + 0.2 * (1 + sg_max + 1 / LQ0) * (Ein(c / 2) / LQ0 ** 2 + (Ein(c) - Ein(c / 2)) / Lh ** 2))
    return -(c / 2) * (thrho / t_hi - 1) + EXG_up(sg_max) + 2 * (Ein(c) + err)

def tail(k, theta, Lstar, t0=0.01, ratio_fine=1.002, ratio_coarse=1.05):
    ell = (k + 1) * Lstar - LN2
    rho = (k + 1) * (0.5 * ell - LN8 + math.log1p(-4 * math.exp(-0.5 * ell))) / (LN2 + ell)
    thrho = theta * rho
    if Lstar < LQ0: return {"ok": False, "why": "L* < ln Q0"}
    t0 = max(t0, LQ0 / Lstar)     # drobne komorki (wzor Abela z |E| <= e_S) tylko powyzej Q0
    eS = ETA / (min(t0 * Lstar, LQ0)) ** 3 + ETA / LQ0 ** 3 + 0.1 * (1 + 1 / LQ0) / LQ0 ** 2
    # drobne komorki t w [t0, 1]
    n = int(math.ceil(math.log(1 / t0) / math.log(ratio_fine)))
    t = t0 * ratio_fine ** np.arange(n + 1); t[-1] = 1.0; t = np.minimum(t, 1.0)
    M = np.empty(n)
    for j in range(n):
        lnT = float(np.min(lnT_bound(CG, t[j + 1], t[j + 1] * Lstar, thrho)))
        if lnT >= 0: return {"ok": False, "why": "T >= 1 w komorce t = %.4f" % t[j + 1]}
        lnratio = K * (-math.log(t[j]) + 2 * eS)
        M[j] = 2 * math.exp(lnratio) * (math.exp(lnT) / -math.expm1(lnT))
    fine_main = float(np.sum(M * np.log(t[1:] / t[:-1])))
    fine_err = eS * (abs(M[0]) + abs(M[-1]) + float(np.sum(np.abs(np.diff(M)))))
    # grube komorki t < t0 (p >= Q0), az do t -> 0 (dodatkowe komorki tylko zwiekszaja sume)
    # po komorce, w ktorej wyraz < 1e-40: dla ustalonego c* (najlepszego w tej komorce) kolejne wyrazy maleja co najmniej o
    # r = exp(K ln(ratio) - (c*/2) theta rho* (ratio - 1)/t), a t maleje, wiec reszta <= wyraz * r/(1 - r)
    coarse = 0.0; th = t0; tail_r = None
    for i in range(100000):
        tl = th / ratio_coarse
        Lb_min = max(LQ0, th * Lstar)
        with np.errstate(over="ignore", invalid="ignore"):
            lb = lnT_bound(CG, th, Lb_min, thrho)
        lb = np.where(np.isnan(lb), np.inf, lb)
        ic = int(np.argmin(lb)); lnT = float(lb[ic])
        lnratio = K * (-math.log(tl) + 2 * eS)
        if lnT >= 0: return {"ok": False, "why": "T >= 1 w grubej komorce t = %.3g" % th}
        term = 2 * math.exp(min(700, lnratio + lnT)) / -math.expm1(lnT) * (math.log(ratio_coarse) + 2 * eS)
        coarse += term
        if term < 1e-40:
            lnr = K * math.log(ratio_coarse) - (CG[ic] / 2) * thrho * (ratio_coarse - 1) / th
            if lnr < math.log(0.5):
                r = math.exp(lnr); coarse += term * r / (1 - r); tail_r = r
                break
        th = tl
    else:
        return {"ok": False, "why": "grube komorki bez zbieznosci"}
    # p < Q0 dokladnie, sigma z siatki SIG (najlepsza dla kazdego p) przy ln z = L*; T(L) <= T(L*) e^(-sigma theta rho* (L - L*)/2),
    # a 1/V(z) rosnie najwyzej jak (L/L*)^K, wiec wyraz maleje z L, gdy sigma theta rho*/2 >= K/L* (warunek sprawdzany)
    sg_ok = SIG * thrho / 2 >= K / Lstar
    if not sg_ok.any(): return {"ok": False, "why": "brak sigma z malejacym wyrazem dla p < Q0"}
    lnxi = 0.5 * (thrho * Lstar - lnq)
    lnTp = np.min(-SIG[sg_ok, None] * lnxi[None, :] + CGd[sg_ok, :nq], axis=0)
    if float(np.max(lnTp)) >= 0: return {"ok": False, "why": "T >= 1 dla p < Q0"}
    lnVz_low = lnV[nq] - K * (math.log(Lstar / LQ0) + eS)
    lndef = lnTp - np.log1p(-np.exp(lnTp))
    exact = float(np.sum((2 / qr) * np.exp(lnV[:nq] - lnVz_low + lndef)))
    # reszty Selberga (tau = 1) i Legendre (z1 = 3): ln(.../(X V(z))); d ln X/dL >= rho*, wiec wyrazy maleja z L, gdy
    # (1 - theta) rho* > (7 + K)/L*, (rho* - 1) > K/L*, rho* > K/L* (sprawdzane)
    mono = {"exact": bool(sg_ok.any()), "rem_D": (1 - theta) * rho > (7 + K) / Lstar, "rem_z": rho - 1 > K / Lstar, "leg": rho > K / Lstar}
    if not all(mono.values()): return {"ok": False, "why": "brak monotonicznosci: %s" % mono}
    lnX = rho * Lstar; lnD = thrho * Lstar
    lnC = EXR[-1] + 6 * eS + 6 * math.log(Lstar / LQ0)
    lnrem = np.logaddexp(LN2 + Lstar, LN2 + lnD + lnC + math.log(math.log(Lstar) + 2))
    rem = math.exp(min(700, lnrem - lnX - lnVz_low))
    leg = math.exp(min(700, -lnX - lnVz_low))
    val = 1 - fine_main - fine_err - coarse - exact - rem - leg
    return {"ok": bool(val > 0), "val": val, "monotone": mono, "coarse_cells": i + 1, "coarse_tail_ratio": tail_r, "fine_main": fine_main, "fine_err": fine_err, "coarse": coarse, "exact": exact,
            "rem": rem, "leg": leg, "rho_star": rho, "eS": eS, "k": k, "theta": theta, "Lstar": Lstar,
            "m_star_log10": ((k + 1) * Lstar - LN2) / math.log(10)}

def Lstar_of(k, log10m):
    return (log10m * math.log(10) + LN2) / (k + 1)

if __name__ == "__main__":
    # tail_rig.py k log10_m* wynik.json : najlepsze theta z siatki dla ogona m >= m*
    k, lm = int(sys.argv_saved[1]), float(sys.argv_saved[2])
    best = None
    for th in (0.5, 0.6, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95):
        r = tail(k, th, Lstar_of(k, lm))
        print(th, r.get("val"), r.get("why", ""), flush=True)
        if r["ok"] and (best is None or r["val"] > best["val"]): best = r
    out = best if best is not None else {"ok": False, "k": k, "log10m_star": lm}
    print(json.dumps(out, indent=1))
    json.dump(out, open(sys.argv_saved[3], "w"), indent=1)
