"""E172 (D32), czesc A: lemat odcinkowy z E165 (e165_cloud/tail_ls_iv.tail_ls_iv, bez zmian, arytmetyka przedzialowa)
na odcinkach ln z in [L, R L] ponizej m = 10^3000. Jedno oszacowanie na odcinek: S(A, z)/(X V(z)) >= val_lo dla kazdego m
z ln z(m) = ln(2m)/(k+1) w odcinku. Odcinki stykaja sie tymi samymi liczbami float; pierwszy zaczyna sie w dolnym
oszacowaniu ln z(10^a), ostatni konczy sie nie nizej niz dolne oszacowanie ln z(10^b_ostatnie) (tam zaczyna sie E165).
Uzycie: segments.py k theta wynik.json a b1 R1 [b2 R2 ...]     (E172_PROC = liczba procesow, domyslnie 4)"""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "e165_cloud"))
ARGV = list(sys.argv); sys.argv = ["x"]
import tail_ls_iv as T


def _seg(a):
    k, th, L, L1 = a
    t1 = time.time()
    r = T.tail_ls_iv(k, th, L, L1=L1)
    r["seconds"] = time.time() - t1
    print("odcinek 10^%.2f..10^%.2f val_lo=%s (%.0f s)" % (r.get("m_star_log10", 0), r.get("m1_log10") or 0,
          r.get("val_lo", r.get("why")), r["seconds"]), flush=True)
    return r


if __name__ == "__main__":
    from multiprocessing import Pool
    k, th, outf, a = int(ARGV[1]), float(ARGV[2]), ARGV[3], float(ARGV[4])
    plan = [(float(ARGV[i]), float(ARGV[i + 1])) for i in range(5, len(ARGV), 2)]
    L = T.Lstar_lo(k, a); Ls = [L]; Rs = []
    for b, R in plan:
        Lend = T.Lstar_lo(k, b)
        while Ls[-1] < Lend:
            Ls.append(Ls[-1] * R); Rs.append(R)
    jobs = [(k, th, Ls[i], Ls[i + 1]) for i in range(len(Ls) - 1)]
    with Pool(int(os.environ.get("E172_PROC", "4"))) as pool:
        segs = pool.map(_seg, jobs, chunksize=1)
    Lend = T.Lstar_lo(k, plan[-1][0])
    out = {"k": k, "theta": th, "log10m_from": a, "plan": plan, "L_grid": Ls, "R": Rs, "L_end_needed": Lend,
           "covered": bool(Ls[-1] >= Lend), "segments": segs, "n_segments": len(segs),
           "all_segments_ok": all(s.get("ok") for s in segs),
           "min_segment_lo": min(s.get("val_lo", -T.INF) for s in segs)}
    json.dump(out, open(outf, "w"), indent=1, default=float)
    print(json.dumps({x: out[x] for x in ("n_segments", "all_segments_ok", "min_segment_lo", "covered")}))
