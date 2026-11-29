"""E173 (D1 = D26, czesc 2): regula r = 7 w arytmetyce przedzialowej dla z >= Q0 = 1e7, czyli od 1e139,5 do 1e5000
(wiersze 494..1367 siatki E134 r7_grid.json i 52 wiersze ext_rows 1e3000..1e5000).

Rachunek jak e145_cloud/richert_iv.check_richert_iv (Richert, tryb 2), z trzema zmianami dla z >= Q0:
 1. Rozklad sumy sum_{q<p} B_q ln q dla q >= Q0: zamiast float64 z E121 (explicit_g._build_large, E124 dodawalo MARG)
    biore scisle dystrybuanty z E172 (two_step_iv.build_large: lambda komorek z gory w przedzialach, wagi Poissona w dol,
    czynnik (1 - RELTOT) na zaokraglenia splotu, MARG 1e-8; masa poczatkowa z dp_g.npz, ktore D36 sprawdzilo scisle).
    Siatka jak w przebiegu float E134: E172_RC = 1.01, E172_BMAX = 720, E172_LG = 3000 (zmienne srodowiska).
    Podmieniam explicit_g.LB i explicit_g.Flarge; uzywaja ich weighted_g.Fz_fun (wielkie sito, gv) i rig_iv_g.cells_part_g
    (dolne Selberga, komorki q >= Q0). Semantyka ta sama: wiersz j = stan w granicy LB[j] (wszystkie q < e^LB[j]),
    indeks k z k H < L; kazda wartosc jest dolnym oszacowaniem P(sum_{q<p} B_q ln q < L) dla p <= e^LB[j].
 2. E2 dla z >= Q0 (e2_iv z E145 konczy sie bledem): sum_{z<=p<y} w_p sum_{nu>=2} 2/p^nu <= sum_{n>=z} 2/(n(n-1))
    = 2/(ceil(z) - 1) <= 2/(z - 1), ln(2/(z-1)) <= ln 2 - ln z + 2e-7 (z > 1e7); liczba poteg p^nu <= N jak w E145
    (cell_sum_iv liczy od Q0, czyli nadmiarowo takze q w (Q0, z): tylko zwieksza E2).
 3. Reszta bez zmian: lower_iv i rankin_z z E128/E117 obsluguja z >= Q0 komorkami (R.cells_setup), upper_ls_iv z E145
    liczy komorki od max(ln z, ln Q0).
Uzycie: r7_big.py i_od i_do wynik.json [czesc n]     (i >= 10000: wiersz ext_rows[i - 10000])
        r7_big.py build                              (tylko zbuduj i zapisz tablice komorek, E173_LCACHE)"""
import json, math, os, sys, time
import numpy as np
os.environ.setdefault("E172_RC", "1.01"); os.environ.setdefault("E172_BMAX", "720"); os.environ.setdefault("E172_LG", "3000")
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..", "..")
sys.path.insert(0, os.path.join(HERE, "..", "e145_cloud")); sys.path.insert(0, os.path.join(HERE, "..", "e172_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import richert_iv as RI
import two_step_iv as TS
sys.argv = _A
WI, R, G = RI.WI, RI.R, RI.G
from iv import IV, iexp, ilog, up, dn

assert float(TS.H) == float(G.H) == 0.01
CACHE = os.environ.get("E173_LCACHE", os.path.join(ROOT, "results", "tnm", "e173", "cloud", "lcdf_rc%s_b%s_lg%s" % (
    os.environ["E172_RC"], os.environ["E172_BMAX"], os.environ["E172_LG"])))

def load_large():
    if os.path.exists(CACHE + "_cdf.npy"):
        return np.load(CACHE + "_LB.npy"), np.load(CACHE + "_cdf.npy", mmap_mode="r")
    t = time.time()
    LB, C, lams = TS.build_large()
    np.save(CACHE + "_LB.npy", LB); np.save(CACHE + "_cdf.npy", C); np.save(CACHE + "_lam.npy", lams)
    print("tablica komorek: %d granic, NBL %d, %.0fs" % (len(LB), C.shape[1], time.time() - t), flush=True)
    return LB, np.load(CACHE + "_cdf.npy", mmap_mode="r")

if len(_A) > 1 and _A[1] == "build":
    load_large(); sys.exit(0)

LB_RIG, LC_RIG = load_large()
NBL = LC_RIG.shape[1]

def Flarge_rig(cidx, L):
    """Dolne oszacowanie P(sum_{q<p} B_q ln q < L), p <= e^{LB_RIG[cidx]}; 0 poza tablica (jak explicit_g.Flarge)."""
    cidx = np.asarray(cidx, dtype=np.int64)
    k = np.minimum(TS.kbelow(L), NBL - 1)
    cidx, k = np.broadcast_arrays(cidx, k)
    ok = (k >= 0) & (cidx < len(LB_RIG)) & (cidx >= 0)
    out = np.zeros(cidx.shape)
    if np.any(ok):
        out[ok] = np.maximum(LC_RIG[cidx[ok], k[ok]], 0.0)
    return out

G.LB = LB_RIG; G.Flarge = Flarge_rig        # weighted_g.Fz_fun i rig_iv_g.cells_part_g czytaja je przy kazdym wywolaniu

_e2_small = RI.e2_iv
def e2_iv_any(lnz_f, lny_f, lnX_lo, lnVz_low, lnm_hi_f):
    if lnz_f < RI.LQ0f: return _e2_small(lnz_f, lny_f, lnX_lo, lnVz_low, lnm_hi_f)
    if lny_f <= lnz_f: return 0.0
    lnN = float((IV(WI.Lwin_hi(lnm_hi_f)) / IV(2.0) + IV(1e-9)).hi)
    cnt = IV(0.0); nu = 2
    while lnN / nu > RI.LQ0f * (1 - 1e-12):
        lnY = min(lny_f, float(up(lnN / nu)))
        if lnY > RI.LQ0f: cnt = cnt + IV(RI.cell_sum_iv(lnY, lny_f))
        nu += 1
    lnt1 = float((R.LN2 - IV(lnz_f) + IV(2e-7) - IV(lnVz_low)).hi)
    t1 = iexp(IV(min(lnt1, 700.0)))
    t2 = iexp(IV(min(float((ilog(IV(3.0) * cnt) - IV(lnX_lo) - IV(lnVz_low)).hi), 700.0))) if cnt.hi > 0 else IV(0.0)
    return float((t1 + t2).hi)
RI.e2_iv = e2_iv_any

if __name__ == "__main__":
    i0, i1, out = int(_A[1]), int(_A[2]), _A[3]
    part, npart = (int(_A[4]), int(_A[5])) if len(_A) > 5 else (0, 1)
    GR = json.load(open(os.path.join(ROOT, "results", "tnm", "e134", "cloud", "r7_grid.json")))
    allrows = [dict(r, key=r["i"]) for r in GR["rows"]] + [dict(r, key=10000 + j) for j, r in enumerate(GR["ext_rows"])]
    rows = [r for r in allrows if i0 <= r["key"] <= i1]
    res = []; t0 = time.time()
    for k in range(part, len(rows), npart):
        rr = rows[k]; f = rr["r7"]; t1 = time.time()
        c = RI.check_richert_iv(7, f["a"], f["b"], rr["log10m_lo"], rr["log10m_hi"])
        res.append({"key": rr["key"], "log10m_lo": rr["log10m_lo"], "log10m_hi": rr["log10m_hi"], "a": f["a"], "b": f["b"],
                    "W_float_m0": f["W"], **c, "sec": round(time.time() - t1, 2)})
        print(rr["key"], round(rr["log10m_lo"], 3), "W_iv=%.6f W_float(m0)=%.6f S=%.6f U=%.5f E2=%.3g %.1fs" % (
            c.get("W_lo", float("nan")), f["W"], c.get("S_lo", 0), c.get("U_hi", 0), c.get("E2_hi", 0), time.time() - t1), flush=True)
        json.dump({"rows": res, "env": {k_: os.environ[k_] for k_ in ("E172_RC", "E172_BMAX", "E172_LG")}}, open(out, "w"),
                  indent=1, default=float)
    print("razem %.0fs" % (time.time() - t0))
