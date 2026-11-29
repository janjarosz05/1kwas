"""E124 (D12c): k = 10 z theta do 0,99 (explicit_g.evaluate na pojedynczych przedzialach [10^a, 10^(a+0,25)])
i ogon k = 10 (tail_g.tail) od 10^1000 i pozniej. Float64, sonda (nie dowod).
Uzycie: k10_theta99.py wynik.json"""
import json, math, sys, time
import numpy as np
ARGV = list(sys.argv); sys.argv = ["x"]
sys.path.insert(0, "/home/user/mmm/tnm/experiments/e121_cloud"); sys.path.insert(0, "/home/user/mmm/tnm/experiments/e116_cloud")
import explicit_g as G
import tail_g as TG
E = G.E
E.THETAS = np.array([0.3, 0.4, 0.5, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95, 0.97, 0.98, 0.99])
PTS = [16, 20, 25, 30, 35, 40, 45, 50, 55, 60, 62, 70, 80, 90, 100, 120, 150, 200, 300, 500, 999.75]
out = {"intervals": [], "tails": []}
for a in PTS:
    t1 = time.time()
    r = G.evaluate(10, a * E.LN10, (a + 0.25) * E.LN10)
    out["intervals"].append({"log10m_lo": a, "S": r["S"], "theta": r["theta"]})
    print("k=10 10^%g S=%.4f th=%s (%.1fs)" % (a, r["S"], r["theta"], time.time() - t1), flush=True)
for lm in (1000, 2000, 3000, 5000):
    for th in (0.95, 0.97, 0.98, 0.99):
        r = TG.tail(10, th, TG.TR.Lstar_of(10, lm))
        out["tails"].append({"log10m_star": lm, "theta": th, "val": r.get("val"), "why": r.get("why")})
        print("ogon k=10 od 10^%g th=%.2f val=%s %s" % (lm, th, r.get("val"), r.get("why", "")), flush=True)
json.dump(out, open(ARGV[1], "w"), indent=1, default=float)
