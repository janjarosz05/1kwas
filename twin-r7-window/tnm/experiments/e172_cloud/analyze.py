"""E172 (D32): zestawienie przebiegu przedzialowego (rows.json), punktu odniesienia float64 (float.json) i odcinkow
(segments_400_3000.json); ocena prognoz. Uzycie: analyze.py rows.json float.json segments.json prediction.json wynik.json"""
import json, math, sys
rows = json.load(open(sys.argv[1])); meta = {k: v for k, v in rows.items() if k != "rows"}; rows = rows["rows"]
flo = json.load(open(sys.argv[2])); seg = json.load(open(sys.argv[3])); pred = json.load(open(sys.argv[4]))
assert len(rows) == len(flo)
for x, y in zip(rows[:-1], rows[1:]): assert x["log10m_hi"] == y["log10m_lo"]
assert rows[0]["log10m_lo"] == 16.0 and rows[-1]["log10m_hi"] >= 400.0

best, meth, d_one, d_two = [], [], [], []
for r, f in zip(rows, flo):
    s1 = r["one"]["S_lo"]; s2 = r["two"]["S_lo"] if "two" in r else -math.inf
    best.append(max(s1, s2)); meth.append("two" if s2 > s1 else "one")
    d_one.append(f["one"] - s1)
    d_two.append(f["two"] - s2 if (f.get("two") is not None and "two" in r) else None)
n = len(rows)
imin = min(range(n), key=lambda i: best[i])
one_fail = [i for i in range(n) if rows[i]["one"]["S_lo"] <= 0]
two_on_fail = [rows[i]["two"]["S_lo"] for i in one_fail]
dt = [x for x in d_two if x is not None]
# float: najlepsze z obu metod (punkt odniesienia dla "ile zabiera arytmetyka przedzialowa")
fbest = [max(f["one"], f["two"]) if f.get("two") is not None else f["one"] for f in flo]
loss_best = [fb - b for fb, b in zip(fbest, best)]
# erratum E138: stare wartosci (wyraz Legendre'a 2^j) wobec poprawionych
old_one = [(f["one_e138_two_step_json"] - f["one"], rows[f["i"]]["log10m_lo"]) for f in flo if f.get("one_e138_two_step_json") is not None]
old_two = [(f["two_e138"] - f["two"], rows[f["i"]]["log10m_lo"]) for f in flo if f.get("two_e138") is not None]
old_two_min = min((f["two_e138"], rows[f["i"]]["log10m_lo"]) for f in flo if f.get("two_e138") is not None)
new_two_min_same = min((f["two"], rows[f["i"]]["log10m_lo"]) for f in flo if f.get("two_e138") is not None)

segs = seg["segments"]
smin = min(segs, key=lambda s: s["val_lo"])
glob_min = min(best[imin], smin["val_lo"])
A = all(b > 0 for b in best) and seg["all_segments_ok"] and seg["covered"]
B_max = max(loss_best); B = B_max <= 1e-4
C = glob_min >= 0.003

def at(lg):
    i = max(j for j in range(n) if rows[j]["log10m_lo"] <= lg)
    r = rows[i]
    return {"log10m": rows[i]["log10m_lo"], "one_lo": r["one"]["S_lo"], "two_lo": r["two"]["S_lo"] if "two" in r else None,
            "float_one": flo[i]["one"], "float_two": flo[i].get("two")}

out = {
    "meta": meta, "intervals": n, "covers_log10m": [rows[0]["log10m_lo"], rows[-1]["log10m_hi"]],
    "all_pass": all(b > 0 for b in best), "min_lo": best[imin], "min_at_log10m": rows[imin]["log10m_lo"], "min_method": meth[imin],
    "one_step_pass": n - len(one_fail), "one_step_fail": len(one_fail),
    "one_step_fail_range": [rows[one_fail[0]]["log10m_lo"], rows[one_fail[-1]]["log10m_hi"]] if one_fail else None,
    "one_step_min_lo": min(r["one"]["S_lo"] for r in rows),
    "two_step_evaluated": sum(1 for r in rows if "two" in r), "two_step_min_on_one_fail": min(two_on_fail) if two_on_fail else None,
    "two_step_min_lo": min(r["two"]["S_lo"] for r in rows if "two" in r),
    "method_counts": {m: meth.count(m) for m in ("one", "two")},
    "float_minus_iv": {"one_max": max(d_one), "one_min": min(d_one), "two_max": max(dt), "two_min": min(dt),
                       "best_max": B_max, "best_min": min(loss_best), "n_best_over_1e-4": sum(1 for x in loss_best if x > 1e-4)},
    "erratum_e138": {"one_in_two_step_json_max_overstatement": max(old_one), "two_max_overstatement": max(old_two),
                     "two_min_old": old_two_min, "two_min_fixed_same_intervals": new_two_min_same,
                     "n_two_overstated_over_1e-5": sum(1 for x, _ in old_two if x > 1e-5)},
    "segments": {"n": seg["n_segments"], "all_ok": seg["all_segments_ok"], "covered": seg["covered"], "min_lo": smin["val_lo"],
                 "min_at_log10m": smin["m_star_log10"], "from_log10m": segs[0]["m_star_log10"], "to_log10m": segs[-1]["m1_log10"]},
    "global_min_lo": glob_min,
    "table": [at(x) for x in (16, 50, 78.5, 92.25, 100, 150, 200, 250, 254.5, 280, 299.75, 300, 312, 350, 399.7)],
    "predictions": {"registered": pred["predictions"], "added": pred.get("added_before_stage_A"),
                    "A_all_pass": A, "B_loss_le_1e-4": B, "B_max_loss": B_max, "C_min_ge_0.003": C, "C_min": glob_min},
}
json.dump(out, open(sys.argv[5], "w"), indent=1, default=float)
print(json.dumps({k: out[k] for k in ("intervals", "all_pass", "min_lo", "min_at_log10m", "min_method", "one_step_fail", "one_step_fail_range",
                                       "two_step_min_on_one_fail", "float_minus_iv", "erratum_e138", "segments", "global_min_lo")}, indent=1, default=float))
print("prognozy: A", A, "B", B, "(max strata %.2e)" % B_max, "C", C, "(min %.6f)" % glob_min)
