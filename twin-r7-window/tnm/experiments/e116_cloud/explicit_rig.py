"""E116 (D7): scisla wersja rachunku E114 dla reguly (k,k) w oknach B.
Okno (m, m + sqrt(m)/4], A = nieparzyste n w oknie, X = sqrt(m)/8 - 1/2 (dolne oszacowanie polowy dlugosci),
sito n(n+2) liczbami pierwszymi 3 <= q < z, z = (2 m_hi)^(1/(k+1)); dodatnie S(A,z) daje regule (k,k) dla m w [m_lo, m_hi].

Postac z deficytem (tozsamosc Buchstaba i dokladne sum_{z1<=p<z} (2/p) V(p) = V(z1) - V(z)):
  S(A,z)/(X V(z)) >= 1 - sum_{z1<=p<z} (2/p) (V(p)/V(z)) (1/(G_p V(p)) - 1) - 3^(pi(z1)-1)/(X V(z)) - sum_p rem_p/(X V(z)),
  G_p V(p) >= max(V(p), 1 - T_p), T_p = xi_p^(-sigma) prod_{q<p} (1 + (2/q)(q^sigma - 1)) (Rankin), xi_p^2 = D/p, D = X^theta,
  rem_p = 2 max(1, min_tau (D/p)^tau prod_{q<p} (1 + 6 q^(-tau))) (reszty Selberga, |r_d| <= 2^nu(d), |lambda| <= 1).
Liczby pierwsze < Q0 = 1e7: dokladnie, po kolei. Powyzej Q0: komorki [a, b) geometryczne w ln p (ln b = ln a (1 + DC)),
najgorszy przypadek w komorce, sumy po liczbach pierwszych z jawnym oszacowaniem
  |theta(x) - x| < 0.2 x / ln^2 x  dla x >= 3 594 641  (Dusart, arXiv:1002.0442v1, Tw. 5.2),
przez sumowanie Abela: sum_{Q0<q<=x} f(q) = I_h(x) +- [E(x) h(x) + E(Q0) h(Q0) + 0.2 A/ln^2 Q0 * I_h(x)],
h = f/ln t, I_h = int_{Q0}^x h, A >= |t h'(t)/h(t)|; dla sum 1/q i sum Rankina calke int E|h'| <= 0.2 A int h/ln^2 t
szacuje po komorkach (ln^2 t >= ln^2 lewego konca), wiec blad bezwzgledny jest ograniczony niezaleznie od z. Suma deficytu po komorkach: wzor Abela na sumach czesciowych
sum 1/q (gorne albo dolne oszacowanie wedlug znaku roznicy wspolczynnikow), wiec blad theta wchodzi raz, nie w kazdej komorce.
Zaokraglenia zmiennoprzecinkowe: rachunek w float64, bez arytmetyki przedzialowej.
Uzycie: explicit_rig.py k lista_przedzialow.json wynik.json   (lista: [[log10 m_lo, log10 m_hi], ...])"""
import json, math, sys
import numpy as np
from scipy.special import expi

Q0 = 10 ** 7
LQ0 = math.log(Q0)
ETA = 0.2
DC = 0.002
GAMMA = 0.5772156649015329
LN3, LN7, LN8, LN2, LN10 = math.log(3), math.log(7), math.log(8), math.log(2), math.log(10)

s = np.ones(Q0 + 1, bool); s[:2] = False
for i in range(2, int(Q0 ** 0.5) + 1):
    if s[i]: s[i * i::i] = False
qr = np.nonzero(s)[0][1:].astype(float)          # nieparzyste liczby pierwsze < 1e7
nq = len(qr); lnq = np.log(qr)
def cum(x):
    out = np.zeros(len(x) + 1); out[1:] = np.cumsum(x); return out
lnV = cum(np.log1p(-2 / qr))
SIG = np.array([0.002, 0.005, 0.01, 0.02, 0.03, 0.05, 0.07, 0.1, 0.15, 0.2, 0.3, 0.5, 1.0])
TAU = np.array([0.0, 0.2, 0.4, 0.6, 0.7, 0.8, 0.85, 0.9, 0.95, 0.98, 1.0])
CGd = np.stack([cum(np.log1p((2 / qr) * np.expm1(sg * lnq))) for sg in SIG])
CR = np.stack([cum(np.log1p(6 * np.exp(-t * lnq))) for t in TAU])
SIGF = np.logspace(-6, 0, 121)    # siatka sigma dla czesci dokladnej (q < Q0) sum Rankina
CGRID = np.logspace(-3, 2.5, 111)  # w komorkach sigma = c/ln b (skala niezalezna od z)
TAUF = np.array([0.0, 0.2, 0.4, 0.6, 0.7, 0.8, 0.85, 0.9, 0.95, 0.98, 1.0])
EXG = np.array([float(np.sum(np.log1p((2 / qr) * np.expm1(sg * lnq)))) for sg in SIGF])
WEX = float(np.sum(2 * lnq / qr)) * math.exp(1e-6 * LQ0)   # EXG(sigma) <= WEX * sigma dla sigma <= 1e-6
def EXG_up(sg):     # gorne oszacowanie sum_{q<Q0} ln(1 + (2/q)(q^sigma - 1)), rosnace w sigma
    idx = np.searchsorted(SIGF, sg)
    out = np.where(idx < len(SIGF), EXG[np.minimum(idx, len(SIGF) - 1)], np.inf)
    return np.where(sg <= SIGF[0], WEX * sg, out)
EXR = np.array([float(np.sum(np.log1p(6 * np.exp(-t * lnq)))) for t in TAUF])
THETAS = np.array([0.3, 0.4, 0.5, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95])

def Ein(y):
    y = np.asarray(y, float); out = np.empty_like(y)
    small = y < 1
    ys = y[small]; acc = np.zeros_like(ys); term = np.ones_like(ys)
    for n in range(1, 30):
        term = term * ys / n; acc += term / n
    out[small] = acc
    big = ~small
    yb = np.minimum(y[big], 700.0)
    out[big] = np.where(y[big] > 700, np.inf, expi(yb) - np.log(yb) - GAMMA)
    return out

def err(I, eh_x, eh_0, A):
    return eh_x + eh_0 + 0.2 * A / LQ0 ** 2 * I

# Sumy po Q0 < q <= x (L = ln x, wektory), dolne i gorne oszacowania
def S1(L):          # f = 1/t
    L = np.asarray(L, float)
    I = np.log(L) - math.log(LQ0); e = err(I, ETA / L ** 3, ETA / LQ0 ** 3, 1 + 1 / LQ0)
    return I - e, I + e
def SG_up(L, sg):   # f = (t^sigma - 1)/t; L wektor komorek (1, n), sg (ns, 1)
    I = Ein(sg * L) - Ein(sg * LQ0)
    ehx = ETA * np.expm1(np.minimum(sg * L, 700)) / L ** 3; eh0 = ETA * np.expm1(sg * LQ0) / LQ0 ** 3
    return I + err(I, ehx, eh0, 1 + sg + 1 / LQ0)
def SR_up(L, ta):   # f = t^(-tau), 0 < tau <= 1; L (1, n), ta (nt, 1); inf przy przepelnieniu
    a = (1 - ta) * L
    with np.errstate(over="ignore", invalid="ignore"):
        Ia = np.where(ta >= 1, np.log(L) - math.log(LQ0), expi(np.minimum(a, 700)) - expi((1 - ta) * LQ0))
        ehx = ETA * np.exp(np.minimum(a, 700)) / L ** 3
        eh0 = ETA * Q0 ** (1 - ta) / LQ0 ** 3
        out = Ia + err(Ia, ehx, eh0, ta + 1 / LQ0)
    return np.where(a > 700, np.inf, out)
def lncnt_up(L):    # ln gornego oszacowania liczby liczb pierwszych w (Q0, x]; dla L > 600 po prostu ln x
    L = np.asarray(L, float); Lc = np.minimum(L, 600)
    I = expi(Lc) - expi(LQ0); e = err(I, ETA * np.exp(Lc) / Lc ** 3, ETA * Q0 / LQ0 ** 3, 1 / LQ0)
    return np.where(L > 600, L, np.log(I + e))
def cnt_lo(L):
    L = np.asarray(L, float); Lc = np.minimum(L, 600)
    I = expi(Lc) - expi(LQ0); e = err(I, ETA * np.exp(Lc) / Lc ** 3, ETA * Q0 / LQ0 ** 3, 1 / LQ0)
    return np.where(L > LQ0, np.maximum(I - e, 0.0), 0.0)

def cells_setup(lnz):
    """Granice komorek i wielkosci niezalezne od theta (Rankin: dwie rodziny sigma, bierzemy lepsza)."""
    if lnz <= LQ0: return None
    # komorki: krok DC w ln p blisko z (ln p >= ln z/100), krok 0,05 nizej (tam deficyt jest rzedu e^(-c u), u >= 50 s)
    Lc = max(LQ0, lnz / 100)
    n1 = int(math.ceil(math.log(Lc / LQ0) / math.log1p(0.05))) if Lc > LQ0 else 0
    low = LQ0 * 1.05 ** np.arange(n1); low = low[low < Lc]
    n2 = int(math.ceil(math.log(lnz / Lc) / math.log1p(DC)))
    high = Lc * (1 + DC) ** np.arange(n2 + 1); high = high[high < lnz]
    Ls = np.concatenate([low, high, [lnz]])
    # sum 1/q: calka bledu int E|h'| <= 0.2 A int h/ln^2 t, po komorkach: sum_i 0.2 A (I_{i+1} - I_i)/L_i^2
    I1 = np.log(Ls) - math.log(LQ0); A1 = 1 + 1 / LQ0
    Eint1 = np.concatenate([[0.0], np.cumsum(0.2 * A1 * np.diff(I1) / Ls[:-1] ** 2)])
    with np.errstate(over="ignore"):
        e1 = ETA / Ls ** 3 + ETA / LQ0 ** 3 + Eint1
    lo1, up1 = I1 - e1, I1 + e1; lo1[0] = up1[0] = 0.0
    K = 2 * (1 + 2.1e-7)
    La, Lb = Ls[:-1], Ls[1:]
    lnratio = K * (up1[-1] - lo1[:-1])
    lnVb_low = lnV[nq] - K * up1[1:]
    with np.errstate(invalid="ignore", over="ignore"):
        # (a) sigma ze stalej siatki SIGF: EXG dokladne, calka bledu skumulowana po komorkach
        sg = SIGF[:, None]
        IG = Ein(sg * Ls[None, :]) - Ein(sg * LQ0)
        fin = np.isfinite(IG)
        dIG = np.diff(np.where(fin, IG, 0.0), axis=1)
        EintG = np.concatenate([np.zeros((len(SIGF), 1)), np.cumsum(0.2 * (1 + sg + 1 / LQ0) * dIG / Ls[None, :-1] ** 2, axis=1)], axis=1)
        eG = ETA * np.expm1(np.minimum(sg * Ls[None, :], 700)) / Ls[None, :] ** 3 + ETA * np.expm1(sg * LQ0) / LQ0 ** 3 + EintG
        SGa = np.where(fin, IG + eG, np.inf)[:, 1:]
        Sa = np.broadcast_to(sg, SGa.shape)
        Ga = EXG[:, None] + 2 * SGa
        # (b) sigma = c/ln b (niezmiennicze wzgledem skali); EXG z gory przez monotonicznosc, calka bledu dzielona w polowie
        Sb = CGRID[:, None] / Lb[None, :]
        Lh = np.maximum(Lb / 2, LQ0)[None, :]
        IGb = Ein(CGRID)[:, None] - Ein(Sb * LQ0)
        IGh = Ein(Sb * Lh) - Ein(Sb * LQ0)
        Eint = 0.2 * (1 + Sb + 1 / LQ0) * (IGh / LQ0 ** 2 + (IGb - IGh) / Lh ** 2)
        SGb = IGb + ETA * np.expm1(np.minimum(CGRID, 700))[:, None] / Lb[None, :] ** 3 + ETA * np.expm1(Sb * LQ0) / LQ0 ** 3 + Eint
        Gb = EXG_up(Sb) + 2 * SGb
    Sg = np.vstack([Sa, Sb]); G = np.vstack([Ga, Gb])
    SR = SR_up(Lb[None, :], TAUF[1:, None])                              # (nt-1, n)
    lc_up = lncnt_up(Lb)
    with np.errstate(over="ignore"):
        cnt = np.exp(np.minimum(lc_up, 700)) - cnt_lo(La)
    lncnt = np.where(Lb > 600, Lb, np.log(np.maximum(cnt, 1e-300)))
    tau0 = EXR[0] + LN7 * np.exp(np.minimum(lc_up, 700))
    return dict(La=La, Lb=Lb, lo1=lo1, up1=up1, lnratio=lnratio, lnVb_low=lnVb_low, G=G, Sg=Sg, SR=SR, lncnt=lncnt, tau0=tau0)

def cells_part(cs, lnD, lnVz_low, lnX):
    if cs is None: return 0.0, -np.inf
    La, Lb = cs["La"], cs["Lb"]
    with np.errstate(invalid="ignore", over="ignore"):
        lnT = np.min(-(cs["Sg"] / 2) * (lnD - Lb[None, :]) + cs["G"], axis=0)
    lnT = np.where(lnD > Lb, lnT, np.inf)
    # ln(1/(G V) - 1): gdy T < 1 i 1 - T >= V(b): ln(T/(1-T)); inaczej ln(1/V(b) - 1) <= -ln V(b)
    lnVb = cs["lnVb_low"]
    use_T = (lnT < 0) & (np.log1p(-np.exp(np.minimum(lnT, -1e-300))) >= lnVb)
    with np.errstate(divide="ignore", invalid="ignore"):
        lndef = np.where(use_T, lnT - np.log1p(-np.exp(np.minimum(lnT, -1e-300))), -lnVb)
    lnM = LN2 + cs["lnratio"] + lndef
    M = np.exp(np.minimum(lnM, 700))
    up1, lo1 = cs["up1"], cs["lo1"]
    dM = M[:-1] - M[1:]
    tot = M[-1] * up1[-1] + float(np.sum(np.where(dM > 0, dM * up1[1:-1], dM * lo1[1:-1])))
    lnY = lnD - La
    cand = np.vstack([cs["tau0"][None, :], TAUF[1:, None] * lnY[None, :] + EXR[1:, None] + 6 * cs["SR"]])
    lnrem = LN2 + np.maximum(0.0, np.min(cand, axis=0))
    lnR = float(np.logaddexp.reduce(lnrem + cs["lncnt"])) - lnX - lnVz_low
    return tot, lnR

def evaluate(k, lnm_lo, lnm_hi):
    lnz = (LN2 + lnm_hi) / (k + 1)
    lnX = 0.5 * lnm_lo - LN8 + math.log1p(-4 * math.exp(-0.5 * lnm_lo))
    iz = int(np.searchsorted(qr, math.exp(min(lnz, 700)))) if lnz < LQ0 + 1 else nq
    if lnz <= LQ0:
        je = iz; lnVz_low = lnV[iz]
    else:
        je = nq; lnVz_low = lnV[nq] - 2 * (1 + 2.1e-7) * float(S1(lnz)[1])
    leg = 1 - math.exp(min(700, je * LN3 - lnX - lnVz_low)) if lnz <= LQ0 else -math.inf
    best = {"L": leg, "S": -math.inf, "theta": None, "z1": None, "lnz": lnz}
    p = qr[:je]; lp = lnq[:je]
    cs = cells_setup(lnz)
    if cs is not None: lnVz_low = lnV[nq] - 2 * (1 + 2.1e-7) * float(cs["up1"][-1])
    ths = THETAS if lnm_lo < 1000 * LN10 else THETAS[-3:]
    for th in ths:
        lnD = th * lnX
        if je > 0:
            lnxi2 = np.maximum(lnD - lp, 0.0); lnxi = 0.5 * lnxi2
            lnT = np.min(-SIG[:, None] * lnxi[None, :] + CGd[:, :je], axis=0)
            T = np.exp(np.minimum(lnT, 50.0))
            Vp = np.exp(lnV[:je])
            gv = np.where(T < 1, np.maximum(Vp, 1 - T), Vp)
            term = (2 / p) * np.exp(lnV[:je] - lnVz_low) * (1 / gv - 1)
            lnrem = LN2 + np.maximum(0.0, np.min(TAU[:, None] * lnxi2[None, :] + CR[:, :je], axis=0))
            term = term + np.exp(np.minimum(lnrem - lnX - lnVz_low, 700))
            suf = np.zeros(je + 1); suf[:je] = np.cumsum(term[::-1])[::-1]
        else:
            suf = np.zeros(1)
        cdef, clnR = cells_part(cs, lnD, lnVz_low, lnX)
        i1 = np.arange(je + 1)
        legerr = np.exp(np.minimum(i1 * LN3 - lnX - lnVz_low, 700))
        val = 1 - suf - legerr - cdef - math.exp(min(clnR, 700))
        j = int(np.argmax(val))
        if val[j] > best["S"]:
            best.update(S=float(val[j]), theta=float(th), z1=float(qr[j]) if j < je else float(math.exp(min(lnz, 700))),
                        cells_deficit=float(cdef))
    return best

if __name__ == "__main__":
    k = int(sys.argv[1]); ivs = json.load(open(sys.argv[2]))
    rows = []
    for a, b in ivs:
        r = evaluate(k, a * LN10, b * LN10)
        rows.append({"log10m_lo": a, "log10m_hi": b, **r})
        print(k, a, b, "L=%.3g S=%.4f th=%s z1=%s" % (r["L"], r["S"], r["theta"], r["z1"]), flush=True)
    json.dump({"k": k, "rows": rows}, open(sys.argv[3], "w"))
