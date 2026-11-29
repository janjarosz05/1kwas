"""Scala czesci przebiegow E117 (k = 16), E119 (r = 10) i E121 (k = 14...11) i wypisuje dziury i minima."""
import json, glob, os
T = "/tmp/claude-0"; R = "/home/user/mmm/results/tnm"

def merge(pattern, key):
    rows = []
    for f in sorted(glob.glob(pattern)): rows += json.load(open(f))["rows"]
    rows.sort(key=lambda r: r["i"])
    return rows

def holes(rows, key, ok=lambda v: v > 0):
    out, cur = [], None
    for r in rows:
        bad = not ok(r[key])
        if bad and cur is None: cur = [r["log10m_lo"], r["log10m_hi"]]
        elif bad: cur[1] = r["log10m_hi"]
        elif cur is not None: out.append(cur); cur = None
    if cur is not None: out.append(cur)
    return out

def summ(rows, key):
    j = min(range(len(rows)), key=lambda i: rows[i][key])
    return {"n": len(rows), "n_pass": sum(r[key] > 0 for r in rows), "min": rows[j][key],
            "min_at": [rows[j]["log10m_lo"], rows[j]["log10m_hi"]], "holes": holes(rows, key),
            "range": [rows[0]["log10m_lo"], rows[-1]["log10m_hi"]]}

res = {}
r16 = merge(T + "/iv16_part?.json", "S_lo")
if r16:
    json.dump({"k": 16, "rows": r16}, open(R + "/e117/cloud/iv_k16.json", "w"))
    res["E117_k16"] = summ(r16, "S_lo")
r10 = merge(T + "/d10_r10_part?.json", "W")
if r10:
    json.dump({"r": 10, "rows": r10}, open(R + "/e119/cloud/r10_rows.json", "w"), default=float)
    res["E119_r10"] = summ(r10, "W")
for k in (14, 13, 12, 11):
    rk = merge(T + "/d8_k%d_part?.json" % k, "S")
    if rk:
        json.dump({"k": k, "rows": rk}, open(R + "/e121/cloud/g_k%d.json" % k, "w"))
        res["E121_k%d" % k] = summ(rk, "S")
print(json.dumps(res, indent=1))
json.dump(res, open(R + "/e121/cloud/merge_summary.json", "w"), indent=1)
