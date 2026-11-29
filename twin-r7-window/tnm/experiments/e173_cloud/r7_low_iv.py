"""E173 / D1d: r = 7 (Richert, tryb 2) w arytmetyce przedzialowej na [1e11; 1e16] cwiartkami dekady, check_richert_iv z E145
(z < 1e7, tablica dp_g sprawdzona scisle w D36). Dla kazdego przedzialu [lo, lo + 0.25] szukam (a, b) na siatce
a = 14..26, b = 4.625..5.5; zapisuje najlepszy wynik W_lo (dolne oszacowanie w przedzialach) i jego (a, b).
Uzycie: r7_low_iv.py lo_od lo_do wynik.json"""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e145_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import richert_iv as RI
sys.argv = _A
lo0, lo1, out = float(_A[1]), float(_A[2]), _A[3]
AS = [14.0, 15.0, 16.0, 17.0, 18.0, 19.0, 20.0, 21.0, 22.0, 24.0, 26.0]
BS = [4.625, 4.75, 4.875, 5.0, 5.125, 5.25, 5.375, 5.5]
res = []; lo = lo0
while lo < lo1 - 1e-9:
    hi = round(lo + 0.25, 10); t = time.time(); best = None; tried = 0
    for a in AS:
        for b in BS:
            try:
                c = RI.check_richert_iv(7, a, b, lo, hi)
            except Exception as e:
                continue
            tried += 1
            if "W_lo" in c and (best is None or c["W_lo"] > best["W_lo"]):
                best = {"a": a, "b": b, **c}
    res.append({"log10m_lo": lo, "log10m_hi": hi, "tried": tried, **(best or {"ok": False})})
    print(lo, hi, "W_lo=%.6f a=%s b=%s %.0fs" % (best["W_lo"], best["a"], best["b"], time.time() - t) if best else "brak", flush=True)
    json.dump({"rows": res}, open(out, "w"), indent=1, default=float)
    lo = hi
