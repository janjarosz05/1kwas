"""E173 (D26 = D1 z 29.11): r = 7 w arytmetyce przedzialowej na srodku [1e36; ...] siatki E134 (r7_grid.json).
Parametry (a, b) z wierszy E134 (pole r7, tryb 0 = gorne E2 bez wag), sprawdzane funkcja check_richert_iv z E145
(tryb 2: wyrazy nu >= 2 z waga w_p; E2 trybu 2 <= E2 trybu 0, wiec W_iv >= W_float - strata IV).
Dziala tylko dla z < Q0 = 1e7 (ograniczenie e2_iv z E145).
Uzycie: run_r7_mid.py i_od i_do wynik.json [czesc n]"""
import json, os, sys, time, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e145_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import richert_iv as RI
sys.argv = _A
i0, i1, out = int(_A[1]), int(_A[2]), _A[3]
part, npart = (int(_A[4]), int(_A[5])) if len(_A) > 5 else (0, 1)
G = json.load(open(os.path.join(HERE, "..", "..", "..", "results", "tnm", "e134", "cloud", "r7_grid.json")))
rows = [r for r in G["rows"] if i0 <= r["i"] <= i1]
res = []
for k in range(part, len(rows), npart):
    rr = rows[k]; f = rr["r7"]; t1 = time.time()
    lnz_f = (math.log(2) + rr["log10m_hi"] * math.log(10)) / f["a"]
    if lnz_f >= RI.LQ0f:
        res.append({"i": rr["i"], "skip": "z >= Q0"}); print(rr["i"], "skip z>=Q0", flush=True); continue
    c = RI.check_richert_iv(7, f["a"], f["b"], rr["log10m_lo"], rr["log10m_hi"])
    res.append({"i": rr["i"], "log10m_lo": rr["log10m_lo"], "log10m_hi": rr["log10m_hi"], "a": f["a"], "b": f["b"],
                "W_float_m0": f["W"], **c, "sec": round(time.time() - t1, 2)})
    print(rr["i"], round(rr["log10m_lo"], 3), "W_iv=%.6f W_float(m0)=%.6f %.1fs" % (c.get("W_lo", float("nan")), f["W"], time.time() - t1), flush=True)
    json.dump({"rows": res}, open(out, "w"), indent=1, default=float)
json.dump({"rows": res}, open(out, "w"), indent=1, default=float)
