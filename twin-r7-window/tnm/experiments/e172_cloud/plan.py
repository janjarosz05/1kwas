"""E172 (D32): plan przebiegu przedzialowego na [1e16; 1e400].
Wiersz: [log10m_lo, log10m_hi, theta_jeden, theta_dwa]. Siatka 0,25 do 1e300 (1136 przedzialow E122/E126), potem gesta
siatka E138 (iloraz 1,001) do pierwszej granicy >= 400 (288 przedzialow). theta: najlepsze z przebiegu float64 (dowolny
wybor daje poprawne oszacowanie): na siatce 0,25 z poprawionego przebiegu two_step_cells.py (float_two_fixed.json:
wyraz Legendre'a 3^j zamiast 2^j), na gestej siatce z one_step_fine_300_3000.json (ls_rule.py, tam blad nie wystepowal).
Obok zapisuje wartosci float do porownania (takze stare z E138).
Uzycie: plan.py plan.json float.json float_two_fixed.json"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, "..", "..", "..", "results", "tnm", "e138", "cloud")
one = json.load(open(os.path.join(R, "one_step_grid.json")))["rows"][:1136]
two = {r["i"]: r for r in json.load(open(os.path.join(R, "two_step.json")))["rows"]}
fine = [r for r in json.load(open(os.path.join(R, "one_step_fine_300_3000.json")))["rows"]]
fix = {r["i"]: r for r in json.load(open(sys.argv[3]))["rows"]}
assert sorted(fix) == list(range(1136))
nf = next(i for i, r in enumerate(fine) if r["log10m_hi"] >= 400.0) + 1
fine = fine[:nf]
plan, flo = [], []
for i, r in enumerate(one):
    f = fix[i]; t = two.get(i)
    assert f["log10m_lo"] == r["log10m_lo"] and f["log10m_hi"] == r["log10m_hi"]
    plan.append([r["log10m_lo"], r["log10m_hi"], f["one"]["theta"], f["two"]["theta"]])
    flo.append({"grid": "0.25", "i": i, "one": f["one"]["S"], "two": f["two"]["S"], "one_ls_rule_e138": r["S"],
                "one_e138_two_step_json": t["one"]["S"] if t else None, "two_e138": t["two"]["S"] if t else None})
for i, r in enumerate(fine):
    plan.append([r["log10m_lo"], r["log10m_hi"], r["theta"], r["theta"]])
    flo.append({"grid": "fine", "i": i, "one": r["S"], "two": None})
for x, y in zip(plan[:-1], plan[1:]): assert x[1] == y[0], (x, y)
assert plan[0][0] == 16.0 and plan[-1][1] >= 400.0
json.dump(plan, open(sys.argv[1], "w")); json.dump(flo, open(sys.argv[2], "w"))
print(len(plan), "przedzialow:", plan[0][:2], "...", plan[-1][:2])
