"""E173 / D1c: ogon r = 7 od 1e5000 (e145_cloud/tail_iv_r.py) bez czesci liczonych w float64.

tail_iv_r.py (E145) i jego dolne oszacowanie tail_iv_g.tail (E124) sa w arytmetyce przedzialowej poza trzema funkcjami
z e121_cloud/tail_g.py, liczonymi w float64 i oslonietymi marginesami (1e-9 wzglednie dla F_c, MARG = 1e-8 dla G V):
  chernoff_F (wykladnik Chernoffa dla czesci A, q < z^tb), build_C (rozklad zlozony Poissona dla czesci C, z^tb <= q < z),
  gv_dp (dolne G V z obu czesci). Tutaj te same wzory w przedzialach, podstawiane w miejsce funkcji z tail_g:
  * chernoff_F_rig: F_c >= sup_{y >= L*} [EXG(c/y) + 2(Ein(c tb) - Ein(c ln Q0 / y) + blad(y))], na kawalkach [y0, y1]
    siatki L* 1.05^i (ostatni kawalek do nieskonczonosci) z monotonicznoscia: EXG rosnie w sigma (rig_iv.EXG_up, siatka
    przedzialowa), Ein rosnie (iv.iein), bledy Dusarta maleja z ln x. Wszystko w przedzialach, wynik w gore.
  * build_C_rig: komorki [tau_i, tau_i+1] jak w E121 (iloraz 1.02); lambda = (2 + 4/Q0)(ln(tau_i+1/tau_i) + e_i) z gory
    (e_i: blad Dusarta na koncach komorki przy ln z = L*, gdzie jest najwiekszy); przesuniecie v = ceil(tau_i+1/HT)
    dokladnie ulamkami; wagi Poissona w dol; splot liczb nieujemnych ze wspolczynnikiem (1 - RELTOT) na zaokraglenia
    (suma bledow wzglednych sprawdzana), jak e172_cloud/two_step_iv.build_large.
  * gv_dp_rig: P(A + C < L) >= P(A < u) P(C < L - u) (A, C niezalezne, rozlaczne zbiory q), P(A >= u) <= e^{-cu + F_c}
    z exp w gore, indeks k z k HT < L - u, L = (theta rho - t)/2 w dol.
Podzial A/C: tb = fl(ln 1e7)/L* z wywolujacych; sprawdzam, ze z^tb > 9 999 991 (najwieksza liczba pierwsza < 1e7) dla
ln z >= L*, wiec zadna liczba pierwsza nie lezy w [z^tb, 1e7) i czesci A (q < 1e7 dokladnie + Ein) i C sie nie nakladaja.
Uzycie: tail_rig_g.py r a b log10m* wynik.json      (E145: 7 24 4.75 5000)"""
import json, math, os, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e145_cloud"))
sys.path.insert(0, os.path.join(HERE, "..", "e116_cloud"))   # tail_g.py ma na sztywno /home/user/mmm/...
_A = list(sys.argv); sys.argv = ["x"]
import tail_iv_r as TR7
sys.argv = _A
TW, TI, R, TGm = TR7.TW, TR7.TI, TR7.R, TR7.TGm
from iv import IV, iexp, ilog, iexpm1, iein, dn, up, INF

LQ0 = R.LQ0; ETA = float(R.ETA); Q0 = float(R.Q0)
CC = np.asarray(TGm.CC, float); HT = float(TGm.HT); RC = float(TGm.RC)
RELTOT = 1e-10
TWO = IV(2.0) + IV(4.0) / IV(Q0)                     # -ln(1 - 2/q) <= (2 + 4/Q0)/q dla q >= Q0
LN_P_BELOW = ilog(IV(9999992.0))                     # z^tb > 9 999 991 <=> tb ln z > ln 9 999 992 (wystarczy >=)


def chernoff_F_rig(c, tb, Lstar):
    assert float((IV(tb) * IV(Lstar)).lo) >= float(LN_P_BELOW.hi), "z^tb ponizej najwiekszej liczby pierwszej < 1e7"
    ctb = IV(float(c)) * IV(float(tb))
    Ein_ctb_hi = float(iein(ctb).hi)
    em_ctb_hi = float(iexpm1(ctb).hi)
    ys = Lstar * 1.05 ** np.arange(400)
    assert ys[0] == Lstar and np.all(np.diff(ys) > 0)
    best = -INF
    for i in range(len(ys)):
        y0 = float(ys[i]); y1 = float(ys[i + 1]) if i + 1 < len(ys) else INF
        sg = float((IV(float(c)) / IV(y0)).hi)                       # sigma = c/y <= c/y0 na kawalku
        lb = IV(float((IV(float(tb)) * IV(y0)).lo))                  # ln z^tb >= tb y0
        err = (IV(ETA) * IV(em_ctb_hi) / (lb * lb * lb) + IV(ETA) * iexpm1(IV(sg) * LQ0) / (LQ0 * LQ0 * LQ0)
               + IV(0.2) * (IV(1.0) + IV(sg) + IV(1.0) / LQ0) * IV(Ein_ctb_hi) / (LQ0 * LQ0))
        e_lo = float(iein(IV(float(c)) * LQ0 / IV(y1)).lo) if math.isfinite(y1) else 0.0
        e_lo = max(e_lo, 0.0)
        exg = float(np.asarray(R.EXG_up(sg)).reshape(-1)[0])
        v = IV(exg) + IV(2.0) * (IV(Ein_ctb_hi) - IV(e_lo) + IV(float(err.hi)))
        best = max(best, float(v.hi))
    return best


def build_C_rig(Lstar, tb, Lmax):
    n = int(math.ceil(math.log(1 / tb) / math.log(RC)))
    tau = tb * RC ** np.arange(n + 1); tau[-1] = 1.0
    assert np.all(np.diff(tau) > 0)
    NBt = int(math.ceil(Lmax / HT)) + 1
    pmf = np.zeros(NBt); pmf[0] = 1.0
    cdfs = [np.ones(NBt)]
    relerr = 0.0; LI = IV(float(Lstar))
    for i in range(n):
        ta, tbb = IV(float(tau[i])), IV(float(tau[i + 1]))
        la, lb = ta * LI, tbb * LI
        e = IV(0.2) / (la * la * la) + IV(0.2) / (lb * lb * lb) + IV(0.1) * (IV(1.0) + IV(1.0) / la) * (
            IV(1.0) / (la * la) - IV(1.0) / (lb * lb))
        lam = float((TWO * (ilog(tbb) - ilog(ta) + e)).hi)
        v = int(math.ceil(Fraction(float(tau[i + 1])) / Fraction(HT)))
        p0 = float(iexp(IV(-lam)).lo)
        new = p0 * pmf; pk = p0; k = 0
        while True:
            k += 1; pk = float(dn(dn(pk * lam) / k))
            if k * v >= NBt or pk < 1e-18: break
            new[k * v:] += pk * pmf[:NBt - k * v]
        relerr += (k + 3) * 1.2e-16
        pmf = new
        cdfs.append(np.maximum(dn(np.cumsum(pmf) * (1 - RELTOT)), 0.0))
    relerr += NBt * 1.2e-16
    assert relerr < RELTOT, relerr
    return tau, np.array(cdfs), NBt


def gv_dp_rig(t_hi, thrho, tau, cdfs, NBt, Fc, tb):
    L = float(dn(dn(float(thrho) - float(t_hi)) * 0.5))
    if L <= 0: return 0.0
    i = int(np.searchsorted(tau, t_hi, side="left")) if t_hi > tb else 0
    i = min(i, len(tau) - 1)
    us = np.linspace(0, L, 401)[1:]
    cu_lo = dn(CC[:, None] * us[None, :])
    arg_hi = up(np.asarray(Fc, float)[:, None] - cu_lo)
    ex_hi = iexp(IV(np.minimum(arg_hi, 0.0))).hi
    pA_lo = np.maximum(dn(1.0 - np.min(ex_hi, axis=0)), 0.0)
    x = dn(L - us)
    k = np.ceil(x / HT * (1 - 1e-12)).astype(np.int64) - 1
    k = np.minimum(k, NBt - 1)
    pC = np.where(k < 0, 0.0, cdfs[i][np.maximum(k, 0)])
    return float(np.max(dn(pA_lo * pC)))


TGm.chernoff_F = chernoff_F_rig
TGm.build_C = build_C_rig
TGm.gv_dp = gv_dp_rig

if __name__ == "__main__":
    r, a, b, lm = int(_A[1]), int(_A[2]), float(_A[3]), float(_A[4])
    res = TR7.tail_iv_r(r, a, b, lm)
    def cv(x):
        if isinstance(x, dict): return {str(k): cv(v) for k, v in x.items()}
        if isinstance(x, np.ndarray): return x.tolist()
        if isinstance(x, (np.floating, np.integer, np.bool_)): return x.item()
        return x
    res = cv(res)
    res["opis"] = "E173 D1c: ogon r = 7 jak E145 tail_iv_r, z chernoff_F/build_C/gv_dp w przedzialach (tail_rig_g.py)"
    print(json.dumps({k: v for k, v in res.items() if k not in ("lows", "ups")}, indent=1))
    if len(_A) > 5: json.dump(res, open(_A[5], "w"), indent=1)
