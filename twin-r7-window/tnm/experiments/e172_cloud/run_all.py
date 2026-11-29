"""E172 (D32): caly przebieg na [1e16; 1e400] w n procesach:
  (a) tablica f1 w float64 (e138_cloud/two_step_cells.py table), jesli nie ma katalog/ftable.npz;
  (b) poprawiony rachunek float64 E138 na 1136 przedzialach siatki 0,25 (katalog/float_two_fixed.json): punkt odniesienia i theta;
  (c) plan (plan.py);  (d) tablica f1 przedzialowa (two_step_iv.py table);  (e) przebieg przedzialowy (two_step_iv.py run).
Uzycie: run_all.py n katalog_roboczy
Wynik: katalog/float_two_fixed.json, plan.json, float.json, rows.json i logi; tablice *.npz zostaja w katalogu (poza gitem).
Potrzebny results/tnm/e121/cloud/dp_g.npz (poza gitem; odtworzenie: python tnm/experiments/e121_cloud/dp_g.py <ta sciezka>)."""
import hashlib, json, os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable; P = os.path.join(HERE, "two_step_iv.py"); F = os.path.join(HERE, "..", "e138_cloud", "two_step_cells.py")
GRID = os.path.join(HERE, "..", "e126_cloud", "intervals_3000.json")
n, W = int(sys.argv[1]), sys.argv[2]
os.makedirs(W, exist_ok=True)
j = lambda *a: os.path.join(W, *a)
FENV = dict(os.environ, E121_TELE="1", E121_RC="1.005", E121_BMAX="260", E121_LG="900")


def par(cmds, logs, env=None):
    ps = [subprocess.Popen(c, stdout=open(l, "w"), stderr=subprocess.STDOUT, env=env) for c, l in zip(cmds, logs)]
    rc = [p.wait() for p in ps]
    if any(rc): sys.exit("blad w procesie: %s (patrz %s)" % (rc, logs))


def stamp(name, t): print("%s: %.0f s" % (name, time.time() - t), flush=True); return time.time()


t = time.time(); T = {}
if not os.path.exists(j("ftable.npz")):
    par([[PY, F, "table", j("ftab_p%d.npz" % i), str(i), str(n)] for i in range(n)], [j("ftab_p%d.log" % i) for i in range(n)], FENV)
    subprocess.check_call([PY, F, "merge", j("ftable.npz")] + [j("ftab_p%d.npz" % i) for i in range(n)], env=FENV)
    for i in range(n): os.remove(j("ftab_p%d.npz" % i))
    t = stamp("tablica float", t)
if not os.path.exists(j("float_two_fixed.json")):
    json.dump(list(range(1136)), open(j("idx.json"), "w"))
    par([[PY, F, "run", "8", j("ftable.npz"), GRID, j("idx.json"), j("frun_p%d.json" % i), str(i), str(n)] for i in range(n)],
        [j("frun_p%d.log" % i) for i in range(n)], FENV)
    rows = []
    for i in range(n): rows += json.load(open(j("frun_p%d.json" % i)))["rows"]
    rows.sort(key=lambda r: r["i"]); assert [r["i"] for r in rows] == list(range(1136))
    json.dump({"k": 8, "env": {k: FENV[k] for k in ("E121_TELE", "E121_RC", "E121_BMAX", "E121_LG")}, "rows": rows}, open(j("float_two_fixed.json"), "w"), default=float)
    for i in range(n): os.remove(j("frun_p%d.json" % i))
    t = stamp("float poprawiony", t)
subprocess.check_call([PY, os.path.join(HERE, "plan.py"), j("plan.json"), j("float.json"), j("float_two_fixed.json")])
if not os.path.exists(j("table.npz")):
    par([[PY, P, "table", j("tab_p%d.npz" % i), str(i), str(n)] for i in range(n)], [j("tab_p%d.log" % i) for i in range(n)])
    subprocess.check_call([PY, P, "merge", j("table.npz")] + [j("tab_p%d.npz" % i) for i in range(n)])
    for i in range(n): os.remove(j("tab_p%d.npz" % i))
    t = stamp("tablica przedzialowa", t)
t1 = time.time()
par([[PY, P, "run", "8", j("table.npz"), j("plan.json"), j("run_p%d.json" % i), str(i), str(n)] for i in range(n)],
    [j("run_p%d.log" % i) for i in range(n)])
rows = []
for i in range(n): rows += json.load(open(j("run_p%d.json" % i)))["rows"]
rows.sort(key=lambda r: r["i"])
plan = json.load(open(j("plan.json"))); assert [r["i"] for r in rows] == list(range(len(plan)))
sha = hashlib.sha256(open(j("table.npz"), "rb").read()).hexdigest()
json.dump({"k": 8, "table_sha256": sha, "seconds_run": time.time() - t1, "processes": n, "rows": rows}, open(j("rows.json"), "w"), default=float)
for i in range(n): os.remove(j("run_p%d.json" % i))
print("przebieg przedzialowy %.0f s, %d przedzialow, tablica sha256 %s" % (time.time() - t1, len(rows), sha[:16]), flush=True)
