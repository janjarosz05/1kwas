"""E173 / D1a, niezalezne sprawdzenie zgrubne: r = 7 w IV na [1e36; 1e139,5] szerszymi przedzialami niz siatka E134
(414 wierszy po 0,25 dekady liczy PC przez run_r7_mid.py). Rachunek ten sam co run_r7_mid.py: check_richert_iv z E145
(tryb 2), z < Q0 = 1e7 na calym przedziale, wiec tablica rozkladu dla q >= Q0 nie jest uzywana (E.cells_setup zwraca
None dla ln z <= ln Q0, Fz_fun bierze tablice dp_g sprawdzona w D36).
Przedzialy: iloraz 1,02 w log10 m od 36 do 45,25 (tam W_float(m0) = 0,055..0,076), iloraz 1,03 od 45,25 do 139,5.
(a, b): z wiersza E134 na dolnym koncu przedzialu; gdy W_lo < 0,01, probuje pary z wiersza na gornym koncu i bierze lepsza.
Uzycie: r7_mid_coarse.py wynik.json [czesc n]"""
import json, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..", "..")
sys.path.insert(0, os.path.join(HERE, "..", "e145_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import richert_iv as RI
sys.argv = _A

GR = json.load(open(os.path.join(ROOT, "results", "tnm", "e134", "cloud", "r7_grid.json")))
ROWS = [r for r in GR["rows"] if 36.0 <= r["log10m_lo"] < 139.5]

def params_at(x):
    """(a, b) wiersza E134 zawierajacego log10 m = x."""
    for r in ROWS:
        if r["log10m_lo"] <= x < r["log10m_hi"]:
            return (r["r7"]["a"], r["r7"]["b"])
    return (ROWS[-1]["r7"]["a"], ROWS[-1]["r7"]["b"])

def edges():
    e = [36.0]
    while e[-1] < 139.5:
        q = 1.02 if e[-1] < 45.25 else 1.03
        nxt = e[-1] * q
        if e[-1] < 45.25 < nxt: nxt = 45.25
        e.append(min(nxt, 139.5))
    return e

E = edges()
IVS = list(zip(E[:-1], E[1:]))
assert IVS[0][0] == 36.0 and IVS[-1][1] == 139.5 and all(IVS[k][1] == IVS[k + 1][0] for k in range(len(IVS) - 1))

if __name__ == "__main__":
    out = _A[1]
    part, npart = (int(_A[2]), int(_A[3])) if len(_A) > 3 else (0, 1)
    res = []; t0 = time.time()
    for k in range(part, len(IVS), npart):
        lo, hi = IVS[k]; t1 = time.time()
        p1 = params_at(lo)
        lnz_hi = (math.log(2) + hi * math.log(10)) / p1[0]
        assert lnz_hi < RI.LQ0f, (k, lo, hi, p1)
        c = RI.check_richert_iv(7, p1[0], p1[1], lo, hi); used = p1
        if not (c.get("W_lo", -1) >= 0.01):
            p2 = params_at(hi * (1 - 1e-9))
            if p2 != p1 and (math.log(2) + hi * math.log(10)) / p2[0] < RI.LQ0f:
                c2 = RI.check_richert_iv(7, p2[0], p2[1], lo, hi)
                if c2.get("W_lo", -1) > c.get("W_lo", -1): c, used = c2, p2
        res.append({"k": k, "log10m_lo": lo, "log10m_hi": hi, "a": used[0], "b": used[1], **c, "sec": round(time.time() - t1, 2)})
        print(k, round(lo, 3), round(hi, 3), "a=%g b=%g W_lo=%.5f %.1fs" % (used[0], used[1], c.get("W_lo", float("nan")), time.time() - t1), flush=True)
        json.dump({"n_przedzialow": len(IVS), "rows": res}, open(out, "w"), indent=1, default=float)
    print("razem %.0fs" % (time.time() - t0))
