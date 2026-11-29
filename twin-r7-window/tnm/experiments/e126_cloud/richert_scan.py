"""E130 (D16): przeglad wag Richerta na probkach (siatka a, b wezsza niz domyslna w ls_weighted, jak w pierwszym przebiegu).
Uzycie: richert_scan.py r wynik.json log10m [log10m ...]"""
import json, sys, time
r, out_path = int(sys.argv[1]), sys.argv[2]; lms = [float(x) for x in sys.argv[3:]]
sys.argv = ["x"]
import ls_weighted as LW
E = LW.E
AS = [12.0, 14.0, 16.0, 18.0, 20.0, 24.0, 28.0]
BS = [4.5, 4.75, 5.0, 5.25, 5.5, 5.75, 6.0, 6.25, 6.5, 6.75, 7.0, 7.25, 7.5]
out = []
for lm in lms:
    t1 = time.time(); lnm = lm * E.LN10
    b = LW.best_richert(r, lnm, lnm + 0.25 * E.LN10, as_=AS, bs=BS)
    if b is None: b = {"W": float("-inf"), "Lam": 0, "b": 0, "a": 0, "S": 0, "U": 0, "E2": 0}
    out.append({"log10m": lm, **b})
    print("richert r=%d 10^%g W=%.4f Lam=%.2f b=%.2f a=%g S=%.4f U=%.4f E2=%.2e (%.0fs)" % (r, lm, b["W"], b["Lam"], b["b"], b["a"], b["S"], b["U"], b["E2"], time.time() - t1), flush=True)
    json.dump(out, open(out_path, "w"), indent=1, default=float)
