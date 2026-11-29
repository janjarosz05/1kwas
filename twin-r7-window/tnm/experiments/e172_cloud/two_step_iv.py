"""E172 (D32): regula (8,8) w oknach B na [1e16; 1e400] w arytmetyce przedzialowej.
Przeniesienie rachunku float64 z E126 (e126_cloud/ls_rule.py: jeden krok, Selberg albo wielkie sito) i E138
(e138_cloud/two_step_cells.py: dwa kroki Buchstaba, takze dla p >= Q0 = 1e7) na przedzialy E117 (e117_cloud/iv.py,
rig_iv.py). Te same wzory, siatki i wybory co w E138; kazda wielkosc ma oszacowanie z wlasciwej strony.

  S(A, z)/(X V(z)) >= 1 - sum_{z1 <= p < z} t_p - 3^{n(z1)}/(X V(z)),   z = (2 m_hi)^(1/(k+1)), X = X(m_lo),
  t_p = min( Selberg: (2/p)(V(p)/V(z))(1/gv - 1) + reszta,   wielkie sito: (2/p)(V(p)/V(z))(c/gv - 1),
             dwa kroki: (2/p)(R(p) + 1,5 V(w1)/X)/V(z) + 2*3^{n1}/(X V(z)) ),
  gv = G_p(Q) V(p) >= max(V(p), 1 - T (Rankin), F) z rozkladu sumy sum_{q<p} B_q ln q (dp_g.npz z E121, komorki Poissona),
  R(p) = sum_{w1 <= q < p} (2/q) V(q) (1 - f1(lam, q)), lam = ln X - ln p - ln q, f1 z tablicy (wiersze lam = 4 + 0,1 j).

Co jest tu scisle, a w E138 bylo w float64:
  * arytmetyka: iv.py (kazde dzialanie 1 ulp na zewnatrz, exp/log wzglednie 1e-12, sumy z oszacowaniem bledu);
  * rozklad dla q < 1e7: zapisane dystrybuanty z dp_g.npz (dystrybuanta DP minus 1e-9, blad DP < 4e-10, E124) minus MARG = 1e-8;
    indeks siatki k z k H < L liczony z zapasem wzglednym 1e-12;
  * rozklad dla q >= 1e7: komorki Poissona jak w E121 (E121_TELE), ale lambda zaokraglone w gore (przedzialy), przesuniecia
    na siatce H dokladnie ulamkami, wagi Poissona w dol, masa poczatkowa = przyrosty monotonicznej obwiedni zapisanej
    dystrybuanty w dol, czynnik (1 - 1e-10) na zaokraglenia splotu (sprawdzany) i MARG = 1e-8 (jak E165);
  * parametr Q wielkiego sita jest wybrany liczba (Q^2 = max(eps e^lam / l, 1) z lam z siatki albo z dolnego ln X):
    gv liczone w dolnym oszacowaniu ln Q, stala c w gornym; dla Q = 1 uzyte oszacowanie jest nie mniejsze od trywialnego;
  * sumy czesciowe C(q) (tablica f1) i masy komorek q liczone blokami (blad wzgledny ok. 2e-13), z jawnym dodatkiem
    na odejmowanie sum czesciowych;
  * wiersz tablicy: najwiekszy lam_j <= dolne oszacowanie lam (porownanie dokladne, bez dodatku 1e-9).
Monotonicznosc uzyta przy tablicy: N(q) = min_{j <= q} [C(q) - C(j) + 3^j e^-lam] ma N(q)/V(q) niemalejace w q (wyrazy
C nieujemne, 3^j rosnie), wiec f1 w granicy siatki q_b >= q jest dolnym oszacowaniem f1 w q; wiersz lam_j <= lam daje
poprawne oszacowanie wprost (Q wybrane z lam_j, c i wyraz Legendre'a maleja z lam).

Uzycie:
  two_step_iv.py table out.npz [czesc n]            tablica f1 (wiersze lam = LAM0 + j DLAM, j = czesc mod n)
  two_step_iv.py merge out.npz czesci.npz ...
  two_step_iv.py run k tablica.npz|- plan.json wynik.json [czesc n]
      plan.json: lista [log10m_lo, log10m_hi, theta_jeden, theta_dwa|null]; tablica "-" = tylko jeden krok
Zmienne: E172_RC (1.005), E172_BMAX (260), E172_LG (900): siatka komorek Poissona jak E121_RC/BMAX/LG w E138."""
import json, math, os, sys, time
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e117_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
from rig_iv import *            # IV, dn, up, lnV, CGd, CR, SIG, TAU, lnq, two_q, qr, nq, cells_setup, lncnt_up, ...
sys.argv = _A

MARG = 1e-8
RELTOT = 1e-10
EPS = np.array([1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 0.01, 0.03, 0.1, 0.3, 1.0])     # jak ls_rule.EPS
EPS2 = np.array([1e-4, 1e-3, 3e-3, 0.01, 0.03, 0.1])                                            # jak two_step.EPS2
LNEPS = ilog(IV(EPS)); LNEPS2 = ilog(IV(EPS2))
LAM0, DLAM, LAMMAX = 4.0, 0.1, 352.0
LNZ_GLOB = 80.0
RC = float(os.environ.get("E172_RC", 1.005)); BMAX = float(os.environ.get("E172_BMAX", 260.0)); LG = float(os.environ.get("E172_LG", 900.0))
TWO = IV(2.0) + IV(4.0) / IV(1e7)        # -ln(1 - 2/q) <= (2 + 4e-7)/q dla q >= 1e7

DP = np.load(os.path.join(HERE, "..", "..", "..", "results", "tnm", "e121", "cloud", "dp_g.npz"))
CPS = DP["cps"]; CDF = DP["cdf"]; H = float(DP["H"]); NB = CDF.shape[1]
assert int(CPS[-1]) == 10 ** 7
CIDX = np.searchsorted(CPS, qr.astype(np.int64), side="left")     # punkt kontrolny c >= p dla kazdej p < Q0
V_lo = iexp(lnV).lo; V_hi = iexp(lnV).hi                           # V(qr[j]) = prod_{q < qr[j]} (1 - 2/q), j = 0..nq


def kbelow(L):
    """Indeksy k z k*H < L (L: dolne oszacowania, wektor); -1, gdy takiego nie ma."""
    L = np.asarray(L, float)
    return np.ceil(L / H * (1 - 1e-12)).astype(np.int64) - 1


def Fex_lo(je, L):
    """Dolne oszacowanie P(sum_{q<p} B_q ln q < L) dla p = qr[:je] z dystrybuant w punktach kontrolnych."""
    k = np.minimum(kbelow(L), NB - 1)
    v = CDF[CIDX[:je], np.maximum(k, 0)] - MARG
    return np.where(k < 0, 0.0, np.maximum(v, 0.0))


def cumsum2(w, B=1024):
    """Sumy czesciowe liczb nieujemnych (dlugosc n + 1, zero na poczatku) liczone blokami; blad wzgledny <= g."""
    n = len(w); nb = -(-n // B)
    pad = np.zeros(nb * B); pad[:n] = w
    inner = np.cumsum(pad.reshape(nb, B), axis=1)
    tot = np.concatenate([[0.0], np.cumsum(inner[:, -1])])
    out = np.empty(n + 1); out[0] = 0.0
    out[1:] = (tot[:-1, None] + inner).ravel()[:n]
    return out, 2 * gam(B + nb + 2)


def ceil_ratio(x, h):
    return int(math.ceil(Fraction(x) / Fraction(h)))


def build_large():
    """Dolne oszacowania dystrybuant sumy S_male + sum_{c' <= c} B_c' N_c' (N_c' ~ Poisson(lam_c')) na siatce H do LG.
    Wiersz c - 1: stan w granicy B_c; dolne oszacowanie P(sum_{q<p} B_q ln q < L) dla kazdego p <= e^{B_c}."""
    NBL = int(math.ceil(LG / H)) + 1
    c0 = np.maximum.accumulate(np.maximum(CDF[-1], 0.0))
    pmf = np.zeros(NBL)
    pmf[:NB] = np.maximum(dn(np.diff(np.concatenate([[0.0], c0]))), 0.0)
    nb = int(math.ceil(math.log(BMAX / LQ0f) / math.log(RC)))
    B = LQ0f * RC ** np.arange(nb + 1)
    assert B[0] == LQ0f
    A1 = IV(1.0) + IV(1.0) / LQ0
    cdfs = np.empty((nb, NBL)); lams = []; relerr = 0.0
    for c in range(1, nb + 1):
        a, b = IV(B[c - 1]), IV(B[c])
        dI = ilog(b) - ilog(a)
        s = dI + IV(ETA) / (b * b * b) + IV(ETA) / (a * a * a) + IV(0.2) * A1 * dI / (a * a)     # sum_{a < ln q <= b} 1/q z gory
        lam = float((TWO * s).hi); lams.append(lam)
        v = ceil_ratio(B[c], H)
        p0 = float(iexp(IV(-lam)).lo)
        new = p0 * pmf; pk = p0; k = 0
        while True:
            k += 1; pk = float(dn(dn(pk * lam) / k))
            if k * v >= NBL or pk < 1e-18: break
            new[k * v:] += pk * pmf[:NBL - k * v]
        relerr += (k + 3) * 1.2e-16
        pmf = new
        cdfs[c - 1] = np.maximum(dn(np.cumsum(pmf) * (1 - RELTOT)) - MARG, 0.0)
    relerr += NBL * 1.2e-16
    assert relerr < RELTOT, relerr
    return B[1:], cdfs, np.array(lams)


LB = LCDF = LLAM = None
def large():
    global LB, LCDF, LLAM
    if LB is None: LB, LCDF, LLAM = build_large()
    return LB, LCDF


def Flarge_lo(cidx, L):
    LBv, C = large(); NBL = C.shape[1]
    k = np.minimum(kbelow(L), NBL - 1)
    v = C[np.minimum(cidx, len(LBv) - 1), np.maximum(k, 0)]
    return np.where((k < 0) | (cidx >= len(LBv)), 0.0, v)


def gv_lo(je, lnxi_lo):
    """Dolne oszacowanie G_p(xi) V(p) dla p = qr[:je]; lnxi_lo >= 0: dolne oszacowania ln xi."""
    lnT = np.full(je, INF)
    for i, sg in enumerate(SIG):
        lnT = np.minimum(lnT, up(up(-(sg * lnxi_lo)) + CGd[i].hi[:je]))
    Thi = iexp(IV(np.minimum(lnT, 50.0))).hi
    g = np.maximum(V_lo[:je], np.where(Thi < 1, dn(1.0 - Thi), 0.0))
    return np.maximum(g, Fex_lo(je, lnxi_lo))


def ls_exact_hi(je, lnX, lnVz_low):
    """Gorne oszacowania (2/p)(V(p)/V(z))(c/gv - 1), min po eps, dla p = qr[:je] (wielkie sito, Q^2 = max(eps X/p, 1))."""
    if je == 0: return np.zeros(0)
    lp = lnq[:je]
    pre = up(two_q.hi[:je] * iexp(IV(lnV.hi[:je]) - IV(lnVz_low)).hi)
    e1 = iexp(lp - IV(lnX)).hi; e0 = float((IV(0.5) * iexp(IV(-lnX))).hi)
    best = np.full(je, INF)
    for i in range(len(EPS)):
        lnQ2_lo = np.maximum(dn(dn(LNEPS.lo[i] + lnX) - lp.hi), 0.0)
        lnQ2_hi = np.maximum(up(up(LNEPS.hi[i] + lnX) - lp.lo), 0.0)
        c_hi = up(up(up(1.0 + iexp(IV(lnQ2_hi) + lp - IV(lnX)).hi) + e1) + e0)
        g = gv_lo(je, 0.5 * lnQ2_lo)
        best = np.minimum(best, up(up(c_hi / g) - 1.0))
    return up(pre * best)


def cell_ls_def_hi(cs, lam):
    """Dla kazdej komorki p in (e^La, e^Lb]: gorne oszacowanie c/gv - 1 (wielkie sito, Q^2 = max(eps e^lam e^-Lb, 1)), min po eps.
    lam: liczba float, dolne oszacowanie ln X (albo lam z tablicy)."""
    Lb = cs["Lb"]; n = len(Lb)
    LBv, _ = large()
    cidx = np.searchsorted(LBv, Lb, side="left")
    e1 = iexp(IV(Lb) - IV(lam)).hi; e0 = float((IV(0.5) * iexp(IV(-lam))).hi)
    dV = iexp(IV(-cs["lnVb_low"])).hi                                   # 1/gv - 1 <= 1/V(b)
    best = np.full(n, INF)
    for i in range(len(EPS)):
        gap_lo = dn(dn(LNEPS.lo[i] + lam) - Lb)
        lnQ2_lo = np.maximum(gap_lo, 0.0)
        lnQ2_hi = np.maximum(up(up(LNEPS.hi[i] + lam) - Lb), 0.0)
        c_hi = up(up(up(1.0 + iexp(IV(lnQ2_hi) + IV(Lb) - IV(lam)).hi) + e1) + e0)
        with np.errstate(invalid="ignore", over="ignore"):
            prod_lo = dn((cs["Sg"] / 2) * np.maximum(gap_lo, 0.0)[None, :])
            lnT = np.min(up(-prod_lo + cs["G"]), axis=0)
        lnT = np.where(gap_lo > 0, lnT, INF)
        Thi = iexp(IV(lnT)).hi
        with np.errstate(divide="ignore", invalid="ignore"):
            dT = np.where(Thi < 1, up(Thi / dn(1.0 - Thi)), INF)
        gvm = Flarge_lo(cidx, 0.5 * lnQ2_lo)
        with np.errstate(divide="ignore", invalid="ignore"):
            dm = np.where(gvm > 0, up(up(1.0 - gvm) / np.maximum(gvm, 1e-300)), INF)
        d = np.minimum(np.minimum(dT, dV), dm)
        with np.errstate(invalid="ignore", over="ignore"):
            dc = up(up(c_hi * d) + up(c_hi - 1.0))                      # c/gv - 1 = c (1/gv - 1) + (c - 1)
        best = np.minimum(best, np.where(np.isnan(dc), INF, dc))
    return best


def abel_hi(cs, M):
    """Gorne oszacowanie sum_c M_c (P_{c+1} - P_c), P_c = sum_{Q0 < q <= e^{L_c}} 1/q w [lo1, up1]."""
    up1, lo1 = cs["up1"], cs["lo1"]
    if not np.all(np.isfinite(M)): return INF
    terms = (IV(M[:-1]) - IV(M[1:])) * IV(lo1[1:-1], up1[1:-1])
    return float(up((IV(M[-1]) * IV(up1[-1])).hi + isum(terms).hi))


def cells_selberg(cs, lnD, lnVz_low, lnX_lo):
    """Selberg w komorkach (jak e124_cloud/rig_iv_g.cells_part_g, rozklad z build_large): (deficyt, ln reszt/(X V(z)))."""
    if cs is None: return 0.0, -INF
    La, Lb = cs["La"], cs["Lb"]
    gap = IV(lnD.lo) - IV(Lb)
    with np.errstate(invalid="ignore", over="ignore"):
        prod = IV(cs["Sg"] / 2) * IV(np.broadcast_to(gap.lo[None, :], cs["Sg"].shape))
        lnT_all = up(-prod.lo + cs["G"])
    lnT = np.min(lnT_all, axis=0)
    lnT = np.where(gap.lo > 0, lnT, INF)
    T = iexp(IV(lnT))
    with np.errstate(divide="ignore", invalid="ignore"):
        ratio = np.where(T.hi < 1, up(T.hi / dn(1 - T.hi)), INF)
        lnrat = np.where(T.hi < 1, ilog(IV(np.maximum(ratio, 1e-320))).hi, INF)
        lnrat = np.where(T.hi <= 0, -INF, lnrat)
    lndef = np.minimum(lnrat, -cs["lnVb_low"])
    Lg = np.maximum(0.5 * dn(lnD.lo - Lb), 0.0)
    LBv, _ = large()
    cidx = np.searchsorted(LBv, Lb, side="left")
    gvm = Flarge_lo(cidx, Lg)
    with np.errstate(divide="ignore", invalid="ignore"):
        lnm_ = np.where(gvm > 0, ilog(IV(np.maximum(up(1.0 - gvm), 1e-300)) / IV(np.maximum(gvm, 1e-300))).hi, INF)
    lndef = np.minimum(lndef, lnm_)
    lnM = (LN2 + IV(cs["lnratio"]) + IV(lndef)).hi
    M = iexp(IV(np.minimum(lnM, 700))).hi
    M = np.where(lnM > 700, INF, M)
    tot_hi = abel_hi(cs, M)
    lnY_hi = (IV(lnD.hi) - IV(La)).hi
    cand_t = (IV(TAUF[1:, None]) * IV(lnY_hi[None, :]) + IV(EXR_hi[1:, None]) + IV(6.0) * IV(cs["SR"])).hi
    cand = np.vstack([cs["tau0"][None, :], cand_t])
    lnrem = (LN2 + IV(np.maximum(0.0, np.min(cand, axis=0)))).hi
    lnR = ilogsumexp_hi(up(lnrem + cs["lncnt"]))
    lnR = float((IV(lnR) - IV(lnX_lo) - IV(lnVz_low)).hi)
    return tot_hi, lnR


# ---------- tablica f1 ----------
def build_groups(j_lo, j_hi, ratio=1.01):
    """Granice indeksow dokladnych liczb pierwszych: komorki geometryczne w ln (dowolny wybor)."""
    b = [j_lo]; lq = lnq.hi
    while b[-1] < j_hi:
        j = int(np.searchsorted(lq, lq[b[-1]] * ratio, side="left"))
        j = max(j, b[-1] + 1); b.append(min(j, j_hi))
    return b


def jgrid():
    return np.array(sorted(set(build_groups(1, nq, ratio=1.01) + [nq])), dtype=np.int64)


def f1_row_lo(lam):
    """lam: liczba float. Zwraca (f1_lo[J] dla J = 0..nq: dolne oszacowanie f1(lam', qr[J]) dla kazdego lam' >= lam,
    N_hi[nq] = gorne oszacowanie C(Q0) - max_{z1' <= Q0}(C(z1') - 3^n e^-lam))."""
    e_l = iexp(lnq - IV(lam)).hi; e0 = float((IV(0.5) * iexp(IV(-lam))).hi)
    best = np.full(nq, INF)
    for i in range(len(EPS2)):
        lnQ2_lo = np.maximum(dn(dn(LNEPS2.lo[i] + lam) - lnq.hi), 0.0)
        c_hi = up(up(up(1.0 + EPS2[i]) + e_l) + e0)                     # 1 + eps + (l + 1/2) e^-lam (dla Q = 1: >= trywialne)
        g = gv_lo(nq, 0.5 * lnQ2_lo)
        best = np.minimum(best, up(up(c_hi / g) - 1.0))
    w = up(up(two_q.hi * V_hi[:nq]) * best)
    C, g2 = cumsum2(w)
    a3 = (IV(np.arange(nq + 1, dtype=float)) * LN3 - IV(lam)).hi
    E3 = np.where(a3 > 700.0, INF, iexp(IV(np.minimum(a3, 700.0))).hi)       # 3^j e^-lam z gory
    E3 = np.maximum.accumulate(E3)
    with np.errstate(invalid="ignore"):
        M = np.maximum.accumulate(dn(C - E3))                                # M[0] = -e^-lam jest skonczone
        N_hi = up(up(C - M) + up(4 * g2 * C * (1 + 1e-15)))
    f = dn(1.0 - up(N_hi / V_lo))
    return f, float(N_hi[nq])


def inner_cell_prefix_hi(cs, lam):
    """Gorne oszacowanie sum_{l in [Q0, e^{L_k})} (2/l) V(l) (c_l/gv_l - 1) dla kazdej granicy k = 0..n."""
    best = cell_ls_def_hi(cs, lam)
    lo1, up1 = cs["lo1"], cs["up1"]
    M = up(2.0 * iexp(IV(lnV.hi[nq]) - IV(2.0) * IV(lo1[:-1])).hi * best)       # V(l) <= V(Q0) e^{-2 lo1(La)}
    n = len(M); out = np.zeros(n + 1)
    if not np.all(np.isfinite(M)):
        out[1:] = INF; return out
    sel = ((IV(M[1:]) - IV(M[:-1])) * IV(lo1[1:n], up1[1:n])).lo                # dolne oszacowanie (M_c - M_{c-1}) P_c
    cs_lo = icumsum(IV(sel)).lo                                                 # cs_lo[j] <= sum_{c=1}^{j}
    k = np.arange(1, n + 1)
    out[1:] = up(up(M[k - 1] * up1[k]) - cs_lo[k - 1])
    return np.maximum(out, 0.0)


def build_table(outf, part=0, npart=1):
    J = jgrid(); cs = cells_setup(LNZ_GLOB)
    lams_all = np.arange(LAM0, LAMMAX + 1e-9, DLAM)
    lams = lams_all[part::npart]
    FJ = np.empty((len(lams), len(J))); N0 = np.empty(len(lams)); FC = np.empty((len(lams), len(cs["Lb"]) + 1))
    lnVk_low = np.concatenate([[lnV.lo[nq]], (IV(lnV.lo[nq]) - K * IV(cs["up1"][1:])).lo])     # V(e^{L_k}) z dolu
    Vk_lo = iexp(IV(lnVk_low)).lo
    t0 = time.time()
    for i, lam in enumerate(lams):
        f, n0 = f1_row_lo(float(lam))
        FJ[i] = f[J]; N0[i] = n0
        pre = inner_cell_prefix_hi(cs, float(lam))
        FC[i] = dn(1.0 - up(up(n0 + pre) / Vk_lo))
        if i % 50 == 0: print("lam", round(float(lam), 2), "%.0fs" % (time.time() - t0), "f1(Q0) =", round(float(f[nq]), 5),
                              "f1 komorki (k = 100, 400):", round(float(FC[i, 100]), 5), round(float(FC[i, 400]), 5), flush=True)
    np.savez(outf, lams=lams, J=J, FJ=FJ, N0=N0, FC=FC, Lcells=np.concatenate([cs["La"][:1], cs["Lb"]]))


def merge_tables(outf, parts):
    ds = [np.load(f) for f in parts]
    lams = np.concatenate([d["lams"] for d in ds]); o = np.argsort(lams)
    lams_all = np.arange(LAM0, LAMMAX + 1e-9, DLAM)
    assert len(lams) == len(lams_all) and np.array_equal(lams[o], lams_all)
    for d in ds: assert np.array_equal(d["J"], ds[0]["J"]) and np.array_equal(d["Lcells"], ds[0]["Lcells"])
    np.savez(outf, lams=lams[o], J=ds[0]["J"], FJ=np.concatenate([d["FJ"] for d in ds])[o], N0=np.concatenate([d["N0"] for d in ds])[o],
             FC=np.concatenate([d["FC"] for d in ds])[o], Lcells=ds[0]["Lcells"])


class Table:
    def __init__(self, f):
        d = np.load(f)
        self.lams, self.J, self.FJ, self.FC, self.Lc = d["lams"], d["J"], d["FJ"], d["FC"], d["Lcells"]
        assert np.array_equal(self.J, jgrid())
    def krow(self, lam):
        """Najwiekszy wiersz j z lams[j] <= lam (lam: dolne oszacowania); -1, gdy brak."""
        lam = np.asarray(lam, float); n = len(self.lams)
        k = np.clip(np.floor((lam - LAM0) / DLAM).astype(np.int64), -1, n - 1)
        for _ in range(3):
            k = np.where((k >= 0) & (self.lams[np.maximum(k, 0)] > lam), k - 1, k)
        assert np.all((k < 0) | (self.lams[np.maximum(k, 0)] <= lam))
        return k
    def fJ(self, lam, jcol):
        k = self.krow(lam)
        return np.where(k < 0, 0.0, np.maximum(self.FJ[np.maximum(k, 0), jcol], 0.0))
    def fC(self, lam, kcell):
        k = self.krow(lam)
        return np.where(k < 0, 0.0, np.maximum(self.FC[np.maximum(k, 0), kcell], 0.0))


W_PREF = W_G = None
def wpref():
    """Sumy czesciowe gornych oszacowan (2/q) V(q) (masy komorek q) z bledem wzglednym W_G."""
    global W_PREF, W_G
    if W_PREF is None: W_PREF, W_G = cumsum2(up(two_q.hi * V_hi[:nq]))
    return W_PREF, W_G


def mass_hi(a, b):
    """Gorne oszacowanie sum_{a <= i < b} (2/q_i) V(q_i) (wektorowo)."""
    P, g = wpref()
    return np.maximum(up(up(P[b] - P[a]) + up(4 * g * P[b] * (1 + 1e-15))), 0.0)


def evaluate(k, a, b, th1, th2, T):
    """Dolne oszacowania S(A,z)/(X V(z)) dla m w [10^a, 10^b]: jeden krok (theta th1) i dwa kroki (theta th2; T: tablica f1)."""
    lnm_lo = IV(a) * LN10; lnm_hi = IV(b) * LN10
    lnz = float(((LN2 + lnm_hi) / IV(float(k + 1))).hi)
    lnX = float((IV(0.5) * lnm_lo - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * lnm_lo))).lo)
    if lnz <= LQ0f:
        je = int(np.sum(lnq.lo < lnz)); lnVz_low = float(lnV.lo[je])
    else:
        je = nq; lnVz_low = None
    cs = cells_setup(lnz)
    if cs is not None:
        lnVz_low = float((IV(lnV.lo[nq]) - K * IV(cs["up1"][-1])).lo)
    lp = lnq[:je]
    invVz_hi = float(iexp(IV(-lnVz_low)).hi)
    tLS = ls_exact_hi(je, lnX, lnVz_low)
    fac = iexp(IV(lnV.hi[:je]) - IV(lnVz_low)).hi
    i1 = np.arange(je + 1, dtype=float)
    leg = iexp(IV(np.minimum((IV(i1) * LN3 - IV(lnX) - IV(lnVz_low)).hi, 700))).hi

    def selberg(th):
        lnD = IV(th) * IV(lnX)
        if je > 0:
            lnxi_lo = np.maximum(dn(lnD.lo - lp.hi), 0.0) * 0.5
            lnxi2_hi = np.maximum(up(lnD.hi - lp.lo), 0.0)
            g = gv_lo(je, lnxi_lo)
            term = up(up(two_q.hi[:je] * fac) * up(up(1.0 / g) - 1.0))
            lnrem = np.full(je, INF)
            for i, t in enumerate(TAU):
                lnrem = np.minimum(lnrem, up((IV(t) * IV(lnxi2_hi)).hi + CR[i].hi[:je]))
            lnrem = (LN2 + IV(np.maximum(0.0, lnrem))).hi
            rem = iexp(IV(np.minimum((IV(lnrem) - IV(lnX) - IV(lnVz_low)).hi, 700))).hi
            term = up(term + rem)
        else:
            term = np.zeros(0)
        cdef, clnR = cells_selberg(cs, lnD, lnVz_low, lnX)
        remc = float(iexp(IV(min(clnR, 700.0))).hi) if np.isfinite(clnR) else (0.0 if clnR < 0 else INF)
        return term, float(up(cdef + remc))

    def finish(term, ctot):
        if je > 0:
            rc = np.cumsum(term[::-1])[::-1]
            suf = np.concatenate([up(rc * (1 + 2 * gam(je))), [0.0]])
        else:
            suf = np.zeros(1)
        val = dn(dn(dn(1.0 - suf) - leg) - ctot)
        j = int(np.argmax(val))
        return float(val[j]), j, float(suf[j])

    out = {"lnz": lnz, "lnX": lnX, "lnVz_low": lnVz_low, "je": je}
    # ----- jeden krok -----
    cLS = INF; M1 = None
    if cs is not None:
        M1 = up(up(2.0 * iexp(IV(cs["lnratio"])).hi) * cell_ls_def_hi(cs, lnX))
        cLS = abel_hi(cs, M1)
    term1, csel1 = selberg(th1)
    n_ls = int(np.sum(tLS < term1))
    termA = np.minimum(term1, tLS)
    c_one = 0.0 if cs is None else min(csel1, cLS)
    S1v, j1, ex1 = finish(termA, c_one)
    out["one"] = {"S_lo": S1v, "theta": th1, "z1": float(qr[j1]) if j1 < je else None, "n_ls": n_ls, "cells_hi": c_one,
                  "cells_ls": bool(cs is not None and cLS < csel1), "exact_hi": ex1}
    if T is None or lnz >= LNZ_GLOB or th2 is None:
        return out
    # ----- dwa kroki -----
    if cs is None:
        lnpi = float(ilog(IV(float(max(je, 1)))).hi)
    else:
        lnpi = float(ilog(IV(float(nq)) + iexp(IV(float(lncnt_up(np.array([lnz]))[0])))).hi)
    n1 = int(max(0, math.floor((lnX + lnVz_low - math.log(2) - 25 * math.log(10) - lnpi) / math.log(3.0))))
    n1 = min(n1, 2000, je - 1 if je > 0 else 0)                          # dowolny wybor w1 = qr[n1]
    n1I = IV(float(n1)) * LN3
    rem_p = float((IV(2.0) * iexp(n1I - IV(lnX) - IV(lnVz_low))).hi)      # 2 * 3^{n1} / (X V(z)) na jedna liczbe p
    rem_tot = float((IV(2.0) * iexp(n1I + IV(lnpi) - IV(lnX) - IV(lnVz_low))).hi)
    leg_w1 = float((IV(1.5) * IV(V_hi[n1]) * iexp(IV(-lnX))).hi)
    Jg = T.J; cols = np.nonzero(Jg > n1)[0]
    qb = [n1]; qcol = []
    for cidx in cols:
        qb.append(int(Jg[cidx])); qcol.append(int(cidx))
        if Jg[cidx] >= je: break
    qb = np.array(qb, dtype=np.int64); qcol = np.array(qcol, dtype=np.int64)
    qend = np.minimum(qb[1:], nq)
    qmass = mass_hi(qb[:-1], qend)
    lnqb = np.where(qb[1:] >= nq, float(LQ0.hi), lnq.hi[np.minimum(qb[1:], nq - 1)])      # ln granicy komorki q (z gory)

    def R_exact(lnpb_hi, jlim):
        """Gorne oszacowanie sum po q < min(p, Q0), q = qr[i], n1 <= i < jlim: (2/q) V(q) (1 - f1)."""
        m = qb[:-1] < jlim
        if not m.any(): return 0.0
        ms = qmass[m].copy()
        last = int(np.nonzero(m)[0][-1])
        if qb[last + 1] > jlim: ms[-1] = float(mass_hi(np.array([qb[last]]), np.array([jlim]))[0])
        lam = dn(dn(lnX - lnpb_hi) - lnqb[m])
        f = T.fJ(lam, qcol[m])
        return float(isum(IV(ms) * IV(up(1.0 - f))).hi)

    T2 = np.full(je, INF)
    if je > n1 + 2:
        pg = build_groups(n1 + 1, je)
        for g in range(len(pg) - 1):
            ja, jb = pg[g], pg[g + 1]
            R = R_exact(float(lnq.hi[jb - 1]), jb - 1)
            coef = float((IV(R) + IV(leg_w1)).hi)
            T2[ja:jb] = up(up(up(two_q.hi[ja:jb] * coef) * invVz_hi) + rem_p)
    cells2 = INF; info_c = {}
    if cs is not None:
        La, Lb = cs["La"], cs["Lb"]; nc = len(Lb)
        kb = np.searchsorted(T.Lc, Lb, side="left")                       # globalna granica >= Lb_c
        assert np.all(kb < len(T.Lc)) and np.all(T.Lc[kb] >= Lb), "komorki poza tablica"
        LaI, LbI = IV(La), IV(Lb)
        dI = ilog(LbI) - ilog(LaI)
        A1 = IV(1.0) + IV(1.0) / LQ0
        dP_up = (dI + IV(ETA) / (LbI * LbI * LbI) + IV(ETA) / (LaI * LaI * LaI) + IV(0.2) * A1 * dI / (LaI * LaI)).hi
        Vup_La = iexp(IV(lnV.hi[nq]) - IV(2.0) * IV(cs["lo1"][:-1])).hi
        cmass = up(up(2.0 * Vup_La) * dP_up)                              # sum_{q in komorce} (2/q) V(q) z gory
        M2 = np.empty(nc)
        for c in range(nc):
            lnpb = float(Lb[c])
            Rx = R_exact(lnpb, nq)
            lam = dn(dn(lnX - lnpb) - Lb[:c + 1])
            f = T.fC(lam, kb[:c + 1])
            Rc = float(isum(IV(cmass[:c + 1]) * IV(up(1.0 - f))).hi)
            M2[c] = float((IV(2.0) * (IV(Rx) + IV(Rc) + IV(leg_w1)) * IV(invVz_hi)).hi)
        Mmin = np.minimum(M1, M2)
        cells2 = float(up(abel_hi(cs, Mmin) + rem_tot))
        info_c = {"cells_ls_one_hi": cLS, "cells_two_hi": cells2, "n_cells": nc, "n_cells_two": int(np.sum(M2 < M1))}
    if th2 == th1: term2, csel2 = term1, csel1
    else: term2, csel2 = selberg(th2)
    termB = np.minimum(np.minimum(term2, tLS), T2)
    n2 = int(np.sum(T2 < np.minimum(term2, tLS)))
    c_two = 0.0 if cs is None else min(csel2, cLS, cells2)
    S2v, j2, ex2 = finish(termB, c_two)
    out["two"] = {"S_lo": S2v, "theta": th2, "z1": float(qr[j2]) if j2 < je else None, "n_two_step": n2, "cells_hi": c_two, "exact_hi": ex2}
    out["info"] = dict(info_c, n1=n1, w1=float(qr[n1]), rem_tot_hi=rem_tot)
    return out


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "table":
        build_table(sys.argv[2], *(int(x) for x in sys.argv[3:5])); sys.exit(0)
    if mode == "merge":
        merge_tables(sys.argv[2], sys.argv[3:]); sys.exit(0)
    if mode == "run":
        k = int(sys.argv[2]); T = None if sys.argv[3] == "-" else Table(sys.argv[3])
        plan = json.load(open(sys.argv[4])); outf = sys.argv[5]
        part, npart = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (0, 1)
        rows = []
        for i in range(part, len(plan), npart):
            a, b, th1, th2 = plan[i]; t1 = time.time()
            r = evaluate(k, a, b, th1, th2, T)
            rows.append({"i": i, "log10m_lo": a, "log10m_hi": b, **r})
            print(k, i, a, b, "jeden S_lo=%.6f" % r["one"]["S_lo"], ("dwa S_lo=%.6f" % r["two"]["S_lo"]) if "two" in r else "", "%.1fs" % (time.time() - t1), flush=True)
            if len(rows) % 20 == 0: json.dump({"k": k, "rows": rows}, open(outf, "w"), default=float)
        json.dump({"k": k, "rows": rows}, open(outf, "w"), default=float)
