"""E116: podsumowanie przebiegow explicit_rig.py (z pliku JSON albo z logu, gdy przebieg jest w toku) i tail_rig.py.
Uzycie: summarize.py katalog_wynikow log_k14 log_k15 log_k16"""
import json, math, os, sys

def rows_from(path_json, path_log):
    if os.path.exists(path_json):
        return json.load(open(path_json))["rows"], "json"
    rows = []
    for line in open(path_log):
        f = line.split()
        if len(f) < 5 or not f[4].startswith("S="): continue
        rows.append({"log10m_lo": float(f[1]), "log10m_hi": float(f[2]), "S": float(f[4][2:]),
                     "theta": None if f[5][3:] == "None" else float(f[5][3:])})
    return rows, "log"

def holes(rows):
    out = []; cur = None
    for r in rows:
        if r["S"] <= 0:
            if cur is None: cur = [r["log10m_lo"], r["log10m_hi"]]
            else: cur[1] = r["log10m_hi"]
        elif cur is not None: out.append(cur); cur = None
    if cur is not None: out.append(cur)
    return out

if __name__ == "__main__":
    D = sys.argv[1]; logs = dict(zip((14, 15, 16), sys.argv[2:5]))
    summ = {}
    for k in (14, 15, 16):
        rows, src = rows_from(os.path.join(D, "rig_k%d.json" % k), logs[k])
        tail = json.load(open(os.path.join(D, "tail_k%d.json" % k)))
        def mn(lo, hi):
            sel = [r for r in rows if r["log10m_lo"] >= lo and r["log10m_hi"] <= hi]
            if not sel: return None
            r = min(sel, key=lambda r: r["S"]); return {"S": round(r["S"], 4), "at_log10m": [r["log10m_lo"], r["log10m_hi"]]}
        contiguous = all(abs(a["log10m_hi"] - b["log10m_lo"]) < 1e-9 * max(1, a["log10m_hi"]) for a, b in zip(rows, rows[1:]))
        summ[k] = {"source": src, "intervals": len(rows), "from_log10m": rows[0]["log10m_lo"], "to_log10m": rows[-1]["log10m_hi"],
                   "contiguous": contiguous, "holes_log10m": holes(rows),
                   "min_1e16_1e111": mn(16, 111.01), "min_1e16_1e300": mn(16, 300.01), "min_1e16_1e1000": mn(16, 1000.01),
                   "tail_from_log10m": round(tail["m_star_log10"], 2), "tail_ok": tail["ok"], "tail_val": round(tail["val"], 4),
                   "tail_theta": tail["theta"]}
        print(k, json.dumps(summ[k]))
    json.dump(summ, open(os.path.join(D, "summary.json"), "w"), indent=1)
