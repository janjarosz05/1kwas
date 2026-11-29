"""E128 (D15): scalenie przebiegu weighted_iv.py run (r = 9 w przedzialach) i ogona tail_iv_w.py; prognozy D15a, D15b.
Uzycie: analyze_e128.py wynik.json ogon.json czesc0.json czesc1.json ..."""
import json, sys
out, tailf = sys.argv[1], sys.argv[2]
rows = []
for f in sys.argv[3:]: rows += json.load(open(f))["rows"]
rows.sort(key=lambda r: r["log10m_lo"])
ok = [r for r in rows if r.get("ok")]
wi = min(rows, key=lambda r: r.get("W_lo", -1e9)); wf = min(rows, key=lambda r: r["W_float"])
dmax = max(abs(r.get("W_lo", -1e9) - r["W_float"]) for r in rows)
tail = json.load(open(tailf))
summ = {"n": len(rows), "pass": len(ok), "min_W_iv": wi.get("W_lo"), "at_log10m_lo": wi["log10m_lo"], "h": wi["h"], "a": wi["a"],
        "min_W_float": wf["W_float"], "min_shift": wi.get("W_lo") - wf["W_float"], "max_abs_iv_minus_float": dmax,
        "tail_ok": tail.get("ok"), "tail_W_lo": tail.get("W_lo"), "tail_from_log10m": tail.get("log10m_star"),
        "fails": [[r["log10m_lo"], r.get("W_lo"), r.get("why")] for r in rows if not r.get("ok")][:50]}
summ["D15a"] = bool(summ["pass"] == 1368 and summ["n"] == 1368 and summ["tail_ok"])
summ["D15b"] = bool(abs(summ["min_shift"]) < 1e-5)
json.dump({"summary": summ, "rows": rows}, open(out, "w"), default=float)
print(json.dumps(summ, indent=1, default=float))
