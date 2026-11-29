"""E126 (D14c) i E130 (D16): sito wazone w oknach B z wielkim sitem w gornych oszacowaniach S(A_p, z), z <= p < y.
S(A_p, z) <= 2((X + 1/2)/p + 1 + Q^2)/G_z(Q) = (2X/p) c/G_z(Q), Q^2 = max(eps X/p, 1), c = 1 + (pQ^2 + p + 1/2)/X
(dwie progresje mod 2p, sito liczbami q < z, omega = 2, L(Q) = G_z(Q)); G_z(Q) V(z) >= max(1 - T (Rankin), F_z(ln Q))
jak w E122. Min po eps z siatki ls_rule.EPS dla kazdego p < Q0 i w kazdej komorce p >= Q0 (wartosci w prawym koncu
komorki: c rosnie, G maleje). Suma po komorkach sum_c w_c (P(Lb_c) - P(La_c)) przez sumowanie Abela z dolnym i gornym
oszacowaniem P z Dusarta (weighted_rig.p_bounds), jak w E122, ale dla dowolnych (niemonotonicznych) wag w_c:
<= w_N up_N - sum_c dw_c (lo_c gdy dw_c > 0, inaczej up_c) - w_0 lo_0. (Pierwsza wersja brala w kazdej komorce
up(Lb) - lo(La), co sumowalo bledy Dusarta ok. 800 razy i zawyzalo U o ok. 0,5; poprawione 26.11 przed raportem.)
Dolne S(A, z)/(X V(z)): ls_rule.evaluate_ls (Selberg albo wielkie sito, co lepsze). Wyrazy nu >= 2 (E2) jak w E119.
Wagi:
  Kuhn (E119): w(n) = 1 - (1/(h+1)) sum_{z<=p<y} nu_p(n(n+2)), r = h + floor((L - h ln z)/ln y), ln y z r (jak E122);
  Richert: w(n) = 1 - (1/Lam) sum_{z<=p<y} nu_p(n(n+2)) (1 - ln p/ln y); w(n) > 0 i n(n+2) z-szorstkie =>
           Omega(n(n+2)) < Lam + ln(n(n+2))/ln y <= Lam + L/ln y; ln y = L/b, Lam = r + 1 - b daje Omega <= r.
W = S - (sum_p lam_p U_p + E2 lam_max), lam_max = 1/(h+1) albo 1/Lam. Float64.
Uzycie: ls_weighted.py scan kuhn|richert r log10m [log10m ...]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "..", "e122_cloud"))
import ls_rule as LR
import weighted_g as WG
W = WG.W; E = WG.E
INF = math.inf
E142 = os.environ.get("E142", "0") == "1"   # E142 (D21): oblicz tez E2 z dokladna liczba poteg (E2m[1]) i z waga Richerta (E2m[2])

def upper_ls(lnz, lny, lnX, DC=0.002):
    """Zwraca (lp, t) dla p < Q0 oraz (La, Lb, u, Pd) dla komorek: U_p/(X V(z)) <= t_p, komorka: <= u * Pd."""
    sg, Gr, tau, Pi = W.rankin_sums(lnz)
    Fz = WG.Fz_fun(lnz)
    lp_ex = np.zeros(0); t_ex = np.zeros(0)
    if lnz < E.LQ0:
        iz = int(np.searchsorted(E.qr, math.exp(lnz))); iy = int(np.searchsorted(E.qr, math.exp(min(lny, E.LQ0))))
        p = E.qr[iz:iy]; lp = E.lnq[iz:iy]
        best = np.full(len(p), INF)
        for eps in LR.EPS:
            lnQ2 = np.maximum(math.log(eps) + lnX - lp, 0.0)
            c = 1 + np.exp(lnQ2 + lp - lnX) + np.exp(lp - lnX) + 0.5 * math.exp(-lnX)
            lnxi = 0.5 * lnQ2
            lnT = np.min(-sg[:, None] * lnxi[None, :] + Gr[:, None], axis=0)
            gv = -np.expm1(np.minimum(lnT, 0.0))
            if Fz is not None: gv = np.maximum(gv, Fz(lnxi))
            with np.errstate(divide="ignore"):
                best = np.minimum(best, np.where(gv > 0, (2 / p) * c / np.maximum(gv, 1e-300), INF))
        lp_ex, t_ex = lp, best
    cells = None
    if lny > E.LQ0:
        a0 = max(lnz, E.LQ0)
        n = int(math.ceil(math.log(lny / E.LQ0) / math.log1p(DC)))
        g = E.LQ0 * (1 + DC) ** np.arange(n + 1)
        Ls = np.unique(np.concatenate([g[g < lny], [a0, lny]]))
        lo1, up1 = W.p_bounds(Ls)
        k0 = int(np.searchsorted(Ls, a0))
        Lc = Ls[k0:]; lo, up = lo1[k0:], up1[k0:]
        La, Lb = Lc[:-1], Lc[1:]
        best = np.full(len(Lb), INF)
        for eps in LR.EPS:
            lnQ2 = np.maximum(math.log(eps) + lnX - Lb, 0.0)
            c = 1 + np.exp(lnQ2 + Lb - lnX) + np.exp(Lb - lnX) + 0.5 * math.exp(-lnX)
            lnxi = 0.5 * lnQ2
            lnT = np.min(-sg[:, None] * lnxi[None, :] + Gr[:, None], axis=0)
            gv = -np.expm1(np.minimum(lnT, 0.0))
            if Fz is not None: gv = np.maximum(gv, Fz(lnxi))
            with np.errstate(divide="ignore"):
                best = np.minimum(best, np.where(gv > 0, 2 * c / np.maximum(gv, 1e-300), INF))
        cells = (La, Lb, best, lo, up)
    return lp_ex, t_ex, cells

def abel_upper(w, lo, up):
    """Gorne oszacowanie sum_c w_c (P_{c+1} - P_c), w_c >= 0, P_c w [lo_c, up_c] (c = 0..n)."""
    if not np.all(np.isfinite(w)): return INF
    dw = np.diff(w)
    mid = np.where(dw > 0, dw * lo[1:-1], dw * up[1:-1])
    return float(w[-1] * up[-1] - np.sum(mid) - w[0] * lo[0])

def e2_terms(lnz, lny, lnX, lnVz_low, lnm_hi):
    """Wyrazy nu >= 2 jak w weighted_g.upper_g (t1 + t2)."""
    if lnz < E.LQ0:
        iy = int(np.searchsorted(E.qr, math.exp(min(lny, E.LQ0))))
        npr_y = iy
    else:
        npr_y = E.nq
    if lny > E.LQ0: npr_y = E.nq + math.exp(min(float(E.lncnt_up(lny)), 700))
    numax = math.floor((W.Lwin(lnm_hi) / 2 + 1e-12) / lnz)
    if lny > E.LQ0: lnpy = float(np.logaddexp(math.log(E.nq), float(E.lncnt_up(lny))))
    else: lnpy = math.log(max(npr_y, 1))
    if lnz < E.LQ0:
        iz2 = int(np.searchsorted(E.qr, math.exp(lnz)))
        sp = float(W.INV2[-1] - W.INV2[iz2]) + 2 / (E.Q0 - 1)
    else:
        sp = 2 / math.expm1(min(lnz, 700))
    t1 = math.exp(math.log(sp) - lnVz_low)
    t2 = math.exp(min(math.log(3 * max(numax, 1)) + lnpy - lnX - lnVz_low, 700))
    return t1 + t2

def _cell_sum(s, lnY, lny, weighted, ngrid=400):
    """Gorne oszacowanie sum_{p pierwsze, e^s < p <= e^lnY, p >= Q0} w(p), w = 1 (weighted=False) albo 1 - ln p/ln y
    (lnY <= ln y). N(u) = #p w (Q0, e^u]: N <= exp(lncnt_up), N(s) >= cnt_lo(s); Abel: w(Y)N(Y) - w(s)N(s) + (1/ln y) int N."""
    cup = lambda u: np.exp(np.asarray(E.lncnt_up(u), float))
    clo = 0.0 if s <= E.LQ0 + 1e-12 else float(E.cnt_lo(s))
    if not weighted: return float(cup(lnY)) - clo
    g = np.linspace(s, lnY, ngrid + 1)
    integral = float(np.sum(cup(g[1:]) * np.diff(g)))
    return (1 - lnY / lny) * float(cup(lnY)) - (1 - s / lny) * clo + integral / lny

def e2_exact(lnz, lny, lnX, lnVz_low, lnm_hi, weighted):
    """E142 (D21): wyrazy nu >= 2 z dokladna liczba poteg. sum_{z<=p<y} w(p) sum_{nu>=2, p^nu <= n_max} (2X/p^nu + 3)/(X V(z)),
    w(p) = 1 (wersja z prognozy) albo w(p) = 1 - ln p/ln y (waga Richerta, dopisane po prognozie). Dla p < Q0 liczba
    nu = floor(ln n_max/ln p) - 1 wprost z tablicy; dla p >= Q0 sumy po nu z _cell_sum. t1 jak dawniej (wersja 1) albo z waga
    i tylko p < y (wersja 2). Przy ln y > 500 zwraca e2_terms (dawne, wieksze)."""
    if lny > 500: return e2_terms(lnz, lny, lnX, lnVz_low, lnm_hi)
    lnN = W.Lwin(lnm_hi) / 2 + 1e-12
    cnt = 0.0; sp = None
    if lnz < E.LQ0:
        iz = int(np.searchsorted(E.qr, math.exp(lnz))); iy = int(np.searchsorted(E.qr, math.exp(min(lny, E.LQ0))))
        p = E.qr[iz:iy]; lp = E.lnq[iz:iy]
        k = np.maximum(np.floor(lnN / lp + 1e-9) - 1, 0.0)
        wv = np.maximum(1 - lp / lny, 0.0) if weighted else np.ones_like(lp)
        cnt += float(np.sum(wv * k))
        if weighted:
            sp = float(np.sum(wv * 2 / (p * (p - 1)))) + (2 / (E.Q0 - 1) if lny > E.LQ0 else 0.0)
    if lny > E.LQ0:
        s = max(lnz, E.LQ0)
        if s > E.LQ0: s -= 1e-9
        nu = 2
        while lnN / nu > s:
            lnY = min(lny, lnN / nu + 1e-9)
            if lnY > s: cnt += _cell_sum(s, lnY, lny, weighted)
            nu += 1
    if sp is None:
        if lnz < E.LQ0:
            iz2 = int(np.searchsorted(E.qr, math.exp(lnz)))
            sp = float(W.INV2[-1] - W.INV2[iz2]) + 2 / (E.Q0 - 1)
        else:
            sp = 2 / math.expm1(min(lnz, 700))
    t1 = math.exp(math.log(sp) - lnVz_low) if sp > 0 else 0.0
    t2 = math.exp(min(math.log(3 * cnt) - lnX - lnVz_low, 700)) if cnt > 0 else 0.0
    return t1 + t2

_LOW = {}
def lower(lnz, lnm_lo, lnm_hi):
    key = (lnz, lnm_lo, lnm_hi)
    if key not in _LOW:
        r = LR.evaluate_ls(0, lnm_lo, lnm_hi, lnz=lnz)
        _LOW[key] = (r["S"], r["lnX"], r["lnVz_low"])
    return _LOW[key]

def kuhn(r, h, a, lnm_lo, lnm_hi):
    R = r - h
    if R < 0: return None
    lnz = (E.LN2 + lnm_hi) / a
    L = W.Lwin(lnm_hi)
    lny = (L - h * lnz) / (R + 1) * (1 + 1e-9)
    if lny <= lnz: return None
    S, lnX, lnVz = lower(lnz, lnm_lo, lnm_hi)
    lp, t, cells = upper_ls(lnz, lny, lnX)
    U = float(np.sum(t)) + (abel_upper(cells[2], cells[3], cells[4]) if cells is not None else 0.0)
    e2 = e2_terms(lnz, lny, lnX, lnVz, lnm_hi)
    return {"W": S - (U + e2) / (h + 1), "S": S, "U": U, "E2": e2, "r": r, "h": h, "a": a, "lnz": lnz, "lny": lny}

def richert(r, a, b, lnm_lo, lnm_hi):
    lnz = (E.LN2 + lnm_hi) / a
    L = W.Lwin(lnm_hi)
    lny = L / b
    Lam = r + 1 - b
    if Lam <= 0 or lny <= lnz: return None
    S, lnX, lnVz = lower(lnz, lnm_lo, lnm_hi)
    lp, t, cells = upper_ls(lnz, lny, lnX)
    U = float(np.sum((1 - lp / lny) * t))
    if cells is not None:
        La, Lb, u, lo, up = cells
        U += abel_upper((1 - La / lny) * u, lo, up)
    e2 = e2_terms(lnz, lny, lnX, lnVz, lnm_hi)
    out = {"W": S - (U + e2) / Lam, "S": S, "U": U, "E2": e2, "r": r, "Lam": Lam, "b": b, "a": a, "lnz": lnz, "lny": lny}
    if E142:
        out["E2m"] = {0: e2, 1: e2_exact(lnz, lny, lnX, lnVz, lnm_hi, False), 2: e2_exact(lnz, lny, lnX, lnVz, lnm_hi, True)}
    return out

AS = [6.0, 8.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 24.0, 28.0, 32.0, 40.0, 48.0]
BS = [4.0, 4.25, 4.5, 4.75, 5.0, 5.25, 5.5, 5.75, 6.0, 6.5, 7.0, 7.5, 8.0, 8.5]

def best_kuhn(r, lnm_lo, lnm_hi, hs=range(1, 12), as_=AS):
    best = None
    for a in as_:
        for h in hs:
            if h > r: continue
            c = kuhn(r, h, a, lnm_lo, lnm_hi)
            if c is not None and np.isfinite(c["W"]) and (best is None or c["W"] > best["W"]): best = c
    return best

def best_richert(r, lnm_lo, lnm_hi, as_=AS, bs=BS):
    best = None
    for a in as_:
        for b in bs:
            c = richert(r, a, b, lnm_lo, lnm_hi)
            if c is not None and np.isfinite(c["W"]) and (best is None or c["W"] > best["W"]): best = c
    return best

if __name__ == "__main__":
    if sys.argv[1] == "scan":
        kind, r = sys.argv[2], int(sys.argv[3]); out = []
        for lm in sys.argv[4:]:
            lm = float(lm); t1 = time.time(); lnm = lm * E.LN10
            b = (best_kuhn if kind == "kuhn" else best_richert)(r, lnm, lnm + 0.25 * E.LN10)
            out.append({"log10m": lm, **b})
            extra = ("h=%d" % b["h"]) if kind == "kuhn" else ("Lam=%.2f b=%.2f" % (b["Lam"], b["b"]))
            print("%s r=%d 10^%g W=%.4f %s a=%g S=%.4f U=%.4f E2=%.2e (%.0fs)" % (kind, r, lm, b["W"], extra, b["a"], b["S"], b["U"], b["E2"], time.time() - t1), flush=True)
        if os.environ.get("OUT"): json.dump(out, open(os.environ["OUT"], "w"), indent=1, default=float)
