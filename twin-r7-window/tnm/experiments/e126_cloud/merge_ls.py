"""E126: scalenie przebiegow ls_rule.py run: czesci (BMAX = 260) i przeliczone wysokie przedzialy (BMAX = 700/720, pole bmax).
Uzycie: merge_ls.py k wynik.json hi.json bmax_hi czesc0.json czesc1.json ..."""
import json, sys
k, out, hi, bmax = int(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4])
rows = {}
for f in sys.argv[5:]:
    for r in json.load(open(f))["rows"]: rows[round(r["log10m_lo"], 9)] = r
nrep = 0
for r in json.load(open(hi))["rows"]:
    key = round(r["log10m_lo"], 9)
    assert key in rows, key
    r = dict(r); r["i"] = rows[key]["i"]; r["bmax"] = bmax; rows[key] = r; nrep += 1
rs = sorted(rows.values(), key=lambda r: r["log10m_lo"])
npass = sum(1 for r in rs if r["S"] > 0)
w = min(rs, key=lambda r: r["S"])
summ = {"k": k, "n": len(rs), "pass": npass, "replaced_hi": nrep, "min_S": w["S"], "at_log10m_lo": w["log10m_lo"], "theta": w["theta"],
        "fails": [[r["log10m_lo"], r["S"]] for r in rs if r["S"] <= 0][:50]}
json.dump({"k": k, "summary": summ, "rows": rs}, open(out, "w"))
print(json.dumps(summ))
