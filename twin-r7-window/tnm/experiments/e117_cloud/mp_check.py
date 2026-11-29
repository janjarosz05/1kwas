"""E117: kontrola z prognozy D9 - probka przeliczonych sum z rig_iv.py w mpmath (30 cyfr) musi lezec w przedzialach."""
import json, sys
import numpy as np
import mpmath as mp
import rig_iv as R
mp.mp.dps = 30
qs = [int(q) for q in R.qr]
lnq = [mp.log(q) for q in qs]
out = {"checks": []}
def chk(name, val, I_lo, I_hi):
    ok = bool(mp.mpf(I_lo) <= val <= mp.mpf(I_hi))
    out["checks"].append({"name": name, "mp": mp.nstr(val, 20), "lo": I_lo, "hi": I_hi, "ok": ok})
    print(name, ok, mp.nstr(val, 17), I_lo, I_hi, flush=True)
# ln V przy kilku indeksach
terms = [mp.log1p(mp.mpf(-2) / q) for q in qs]
cs = [mp.mpf(0)]
for t in terms: cs.append(cs[-1] + t)
for j in [1, 10, 1000, 100000, len(qs)]:
    chk("lnV[%d]" % j, cs[j], float(R.lnV.lo[j]), float(R.lnV.hi[j]))
# CGd (sigma = 0.002, 0.1, 1.0) przy kilku indeksach
for i in [0, 7, 12]:
    sg = mp.mpf(float(R.SIG[i]))
    c = mp.mpf(0); idx = {10, 5000, len(qs)}
    for j, (q, l) in enumerate(zip(qs, lnq), 1):
        c += mp.log1p(mp.mpf(2) / q * mp.expm1(sg * l))
        if j in idx: chk("CGd[sig=%g][%d]" % (float(R.SIG[i]), j), c, float(R.CGd[i].lo[j]), float(R.CGd[i].hi[j]))
# EXG przy trzech sigma
for i in [0, 60, 120]:
    sg = mp.mpf(float(R.SIGF[i]))
    v = mp.fsum(mp.log1p(mp.mpf(2) / q * mp.expm1(sg * l)) for q, l in zip(qs, lnq))
    chk("EXG[sig=%g]" % float(R.SIGF[i]), v, float(R.EXG.lo[i]), float(R.EXG.hi[i]))
out["all_ok"] = all(c["ok"] for c in out["checks"])
print("all_ok", out["all_ok"])
json.dump(out, open(sys.argv[1], "w"), indent=1)
