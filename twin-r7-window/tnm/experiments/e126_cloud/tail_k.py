"""E126: ogon (lemat ogona E116/E121 z dokladnym G, float64) dla regul (k,k) od m*, z theta do 0,98.
Uzycie: tail_k.py k log10m* wynik.json [theta ...]"""
import json, sys
ARGV = list(sys.argv); sys.argv = ["x"]
sys.path.insert(0, "/home/user/mmm/tnm/experiments/e121_cloud")
import tail_g as TG
k, lm = int(ARGV[1]), float(ARGV[2])
ths = [float(x) for x in ARGV[4:]] or [0.9, 0.95, 0.97, 0.98]
best = None; allr = {}
for th in ths:
    r = TG.tail(k, th, TG.TR.Lstar_of(k, lm))
    allr[th] = r.get("val") if r.get("ok") else r.get("why")
    print(k, lm, th, allr[th], flush=True)
    if r.get("ok") and (best is None or r["val"] > best["val"]): best = r
out = dict(best) if best is not None else {"ok": False}
out.update(k=k, log10m_star=lm, by_theta=allr)
json.dump(out, open(ARGV[3], "w"), indent=1, default=float)
