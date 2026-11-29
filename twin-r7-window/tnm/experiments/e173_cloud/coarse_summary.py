"""E173: zbiorcze sprawdzenie przebiegow zgrubnych (r7_big_coarse.py, r7_mid_coarse.py).
Sprawdza: przedzialy z czesci skladaja sie bez luk w [lo0, hi_end], kazdy ma "ok" i W_lo > 0; zapisuje minimum.
Uzycie: coarse_summary.py lo0 hi_end wynik.json czesc0.json czesc1.json ..."""
import json, sys
lo0, hi_end, out = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
rows, nprz = [], set()
for f in sys.argv[4:]:
    d = json.load(open(f))
    rows += d["rows"]; nprz.add(d["n_przedzialow"])
assert len(nprz) == 1, nprz
n = nprz.pop()
rows.sort(key=lambda r: r["k"])
assert [r["k"] for r in rows] == list(range(n)), "brak lub powtorzony przedzial"
assert rows[0]["log10m_lo"] == lo0 and rows[-1]["log10m_hi"] == hi_end
assert all(rows[i]["log10m_hi"] == rows[i + 1]["log10m_lo"] for i in range(n - 1)), "luka miedzy przedzialami"
bad = [r["k"] for r in rows if not (r.get("ok") and r.get("W_lo", -1) > 0)]
mn = min(rows, key=lambda r: r["W_lo"])
pairs = sorted({(r["a"], r["b"]) for r in rows})
res = {"zakres_log10m": [lo0, hi_end], "n_przedzialow": n, "zle": bad, "wynik": "OK" if not bad else "ZLE",
       "W_lo_min": mn["W_lo"], "min_w": [mn["log10m_lo"], mn["log10m_hi"]], "min_ab": [mn["a"], mn["b"]],
       "pary_ab": pairs, "max_iloraz": max(r["log10m_hi"] / r["log10m_lo"] for r in rows),
       "sekundy": round(sum(r.get("sec", 0) for r in rows), 1), "pliki": sys.argv[4:]}
json.dump(res, open(out, "w"), indent=1)
print(json.dumps(res, indent=1))
