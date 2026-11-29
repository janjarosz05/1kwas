"""E173 / D1b, wersja zgrubna: r = 7 w IV na [1e139,5; 1e5000] przedzialami o ilorazie 1,03 w log10 m (121 przedzialow
zamiast 926 wierszy siatki E134). Rachunek identyczny jak r7_big.py (import r7_big: scisle komorki E172 dla z >= 1e7,
E2 <= 2/(z - 1)); przedzial [lo, hi] w log10 m jest sprawdzany w calosci (dlugosc okna z dolnego konca, granice sita z
gornego). Parametry: (a, b) = (20, 4.75) jak E134 do 1e3000, (22, 4.625) jak E134 ext powyzej; gdy W_lo < 0.01, probuje
tez drugiej pary i bierze lepsza. Test przed przebiegiem: iloraz 1,03 daje W_lo 0,038..0,047, 1,05 tylko 0,00003..0,014.
Uzycie: r7_big_coarse.py wynik.json [czesc n]"""
import json, math, os, sys, time
_A = list(sys.argv); sys.argv = ["x"]
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r7_big as B
sys.argv = _A
RI = B.RI
RATIO, LO0, HI_END = 1.03, 139.5, 5000.0
los = [LO0]
while los[-1] * RATIO < HI_END:
    los.append(los[-1] * RATIO)
edges = los + [HI_END]
iv = list(zip(edges[:-1], edges[1:]))
assert iv[0][0] == LO0 and iv[-1][1] == HI_END and all(iv[k][1] == iv[k + 1][0] for k in range(len(iv) - 1))
out = _A[1]
part, npart = (int(_A[2]), int(_A[3])) if len(_A) > 3 else (0, 1)
P1, P2 = (20.0, 4.75), (22.0, 4.625)
res = []; t0 = time.time()
for k in range(part, len(iv), npart):
    lo, hi = iv[k]; t1 = time.time()
    first = P1 if hi <= 3000.0 else P2
    c = RI.check_richert_iv(7, first[0], first[1], lo, hi); used = first
    if not (c.get("W_lo", -1) >= 0.01):
        other = P2 if first == P1 else P1
        c2 = RI.check_richert_iv(7, other[0], other[1], lo, hi)
        if c2.get("W_lo", -1) > c.get("W_lo", -1): c, used = c2, other
    res.append({"k": k, "log10m_lo": lo, "log10m_hi": hi, "a": used[0], "b": used[1], **c, "sec": round(time.time() - t1, 2)})
    print(k, round(lo, 3), round(hi, 3), "a=%g b=%g W_lo=%.5f %.1fs" % (used[0], used[1], c.get("W_lo", float("nan")), time.time() - t1), flush=True)
    json.dump({"n_przedzialow": len(iv), "iloraz": RATIO, "rows": res}, open(out, "w"), indent=1, default=float)
print("razem %.0fs" % (time.time() - t0))
