"""E119 (D10): jawne sito wazone w oknach B. Okno (m, m + sqrt(m)/4], A = nieparzyste n w oknie, X = sqrt(m)/8 - 1/2.
Wagi Kuhna z krotnosciami: dla n z n(n+2) bez dzielnika pierwszego 3 <= q < z
  w(n) = 1 - lambda * sum_{z <= p < y} nu_p(n(n+2)),  lambda = 1/(h+1),
  W = sum w(n) = S(A, z) - lambda * sum_{z<=p<y} S(A_p, z) - lambda * sum_{z<=p<y, nu>=2} S(A_{p^nu}, z).
W > 0 daje n z sum_{z<=p<y} nu_p <= h, wiec Omega(n) + Omega(n+2) <= h + floor((L - h ln z)/ln y), L = ln((m+l)(m+l+2)).
Dolne S(A,z)/(X V(z)): rachunek E116 (explicit_rig.py) z dowolnym z. Gorne S(A_p, z) <= (2X/p) V(z)/(1 - T_p) + R_p (Selberg z
poziomem xi^2 = D/p, D = X^theta2, G V(z) >= 1 - T_p z Rankina, T_p = xi^(-sigma) prod_{q<z} (1 + (2/q)(q^sigma - 1))),
R_p <= 2 max(1, min_tau (D/p)^tau prod_{q<z} (1 + 6 q^(-tau))). Wyrazy nu >= 2: |A_{p^nu}| <= 2X/p^nu + 3, wiec razem
<= 2X/(z-1) + 3 nu_max pi(y). Reszty |r_d| <= 2^nu(d): glowny wyraz X' = floor(l)/2 >= X (patrz e117_cloud/rig_iv.py).
Sumy po p >= Q0 = 1e7: komorki w ln p, wzor Abela na sumach czesciowych sum 1/q z Dusartem (jak E116).
Rachunek w float64, bez arytmetyki przedzialowej (jak E116).
Uzycie: weighted_rig.py scan r log10m [log10m ...]  albo  weighted_rig.py run plan.json wynik.json [czesc nczesci]"""
import json, math, os, sys, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "e116_cloud"))
import explicit_rig as E

LNH = 0.0
LN3 = math.log(2.0)   # reszty Selberga 2 * 2^nu(d) (nazwa historyczna)
INF = math.inf
THETAS = E.THETAS


def lower(lnz, lnm_lo, thetas=THETAS):
    """Dolne oszacowanie S(A, z)/(X V(z)) (E116 z dowolnym z). Zwraca (S, theta, lnX, lnVz_low)."""
    lnX = 0.5 * lnm_lo - E.LN8 + math.log1p(-4 * math.exp(-0.5 * lnm_lo))
    iz = int(np.searchsorted(E.qr, math.exp(min(lnz, 700)))) if lnz < E.LQ0 + 1 else E.nq
    if lnz <= E.LQ0:
        je = iz; lnVz_low = E.lnV[iz]
    else:
        je = E.nq; lnVz_low = E.lnV[E.nq] - 2 * (1 + 2.1e-7) * float(E.S1(lnz)[1])
    cs = E.cells_setup(lnz)
    if cs is not None: lnVz_low = E.lnV[E.nq] - 2 * (1 + 2.1e-7) * float(cs["up1"][-1])
    best = (-INF, None)
    p = E.qr[:je]; lp = E.lnq[:je]
    for th in thetas:
        lnD = th * lnX
        if je > 0:
            lnxi2 = np.maximum(lnD - lp, 0.0); lnxi = 0.5 * lnxi2
            lnT = np.min(-E.SIG[:, None] * lnxi[None, :] + E.CGd[:, :je], axis=0)
            T = np.exp(np.minimum(lnT, 50.0))
            Vp = np.exp(E.lnV[:je])
            gv = np.where(T < 1, np.maximum(Vp, 1 - T), Vp)
            term = (2 / p) * np.exp(E.lnV[:je] - lnVz_low) * (1 / gv - 1)
            lnrem = LN3 + np.maximum(0.0, np.min(E.TAU[:, None] * lnxi2[None, :] + E.CR[:, :je], axis=0))
            term = term + np.exp(np.minimum(lnrem - lnX - lnVz_low, 700))
            suf = np.zeros(je + 1); suf[:je] = np.cumsum(term[::-1])[::-1]
        else:
            suf = np.zeros(1)
        cdef, clnR = E.cells_part(cs, lnD, lnVz_low, lnX)
        clnR = clnR + LNH
        i1 = np.arange(je + 1)
        legerr = np.exp(np.minimum(i1 * E.LN3 + LNH - lnX - lnVz_low, 700))
        val = 1 - suf - legerr - cdef - math.exp(min(clnR, 700))
        j = int(np.argmax(val))
        if val[j] > best[0]: best = (float(val[j]), float(th))
    return best[0], best[1], lnX, lnVz_low


INV2 = np.concatenate([[0.0], np.cumsum(2 / (E.qr * (E.qr - 1)))])
_RS = {}
def rankin_sums(lnz):
    if lnz not in _RS: _RS[lnz] = _rankin_sums(lnz)
    return _RS[lnz]

def _rankin_sums(lnz):
    """Gorne oszacowania ln prod_{q<z} (1 + (2/q)(q^s - 1)) na siatce s oraz ln prod_{q<z} (1 + 6 q^(-tau)) na siatce tau."""
    if lnz <= E.LQ0:
        iz = int(np.searchsorted(E.qr, math.exp(lnz)))
        return E.SIG, E.CGd[:, iz], E.TAU, E.CR[:, iz]
    sg = np.concatenate([E.SIGF, E.CGRID / lnz])
    with np.errstate(over="ignore", invalid="ignore"):
        G = E.EXG_up(sg) + 2 * E.SG_up(lnz, sg)
    G = np.where(np.isfinite(G), G, INF)
    tau = E.TAUF
    Pi = np.empty(len(tau))
    Pi[0] = E.EXR[0] + E.LN7 * math.exp(min(float(E.lncnt_up(lnz)), 700))
    Pi[1:] = E.EXR[1:] + 6 * E.SR_up(np.array([[lnz]]), tau[1:, None])[:, 0]
    return sg, G, tau, Pi


def p_bounds(Ls):
    """Dolne i gorne oszacowania P(x) = sum_{Q0 < q <= x} 1/q w punktach Ls (rosnace, Ls[0] = LQ0), jak w cells_setup."""
    I1 = np.log(Ls) - math.log(E.LQ0); A1 = 1 + 1 / E.LQ0
    Eint1 = np.concatenate([[0.0], np.cumsum(0.2 * A1 * np.diff(I1) / Ls[:-1] ** 2)])
    e1 = E.ETA / Ls ** 3 + E.ETA / E.LQ0 ** 3 + Eint1
    lo1, up1 = I1 - e1, I1 + e1; lo1[0] = up1[0] = 0.0
    return np.maximum(lo1, 0.0), up1


def upper(lnz, lny, lnX, lnVz_low, theta2, lnm_hi, DC=0.002):
    """Gorne oszacowanie [sum_{z<=p<y} S(A_p, z) + sum_{nu>=2} S(A_{p^nu}, z)]/(X V(z)): (main, rem, e2)."""
    if lny <= lnz: return 0.0, 0.0, 0.0
    lnD = theta2 * lnX
    if lnD <= lny: return INF, INF, INF
    sg, G, tau, Pi = rankin_sums(lnz)
    main = 0.0; lnrems = []
    # p < Q0 dokladnie
    if lnz < E.LQ0:
        iz = int(np.searchsorted(E.qr, math.exp(lnz))); iy = int(np.searchsorted(E.qr, math.exp(min(lny, E.LQ0))))
        p = E.qr[iz:iy]; lp = E.lnq[iz:iy]
        if len(p):
            lnT = np.min(-(sg[:, None] / 2) * (lnD - lp[None, :]) + G[:, None], axis=0)
            if np.max(lnT) >= 0: return INF, INF, INF
            main += float(np.sum((2 / p) / -np.expm1(lnT)))
            lr = LN3 + np.maximum(0.0, np.min(tau[:, None] * (lnD - lp[None, :]) + Pi[:, None], axis=0))
            lnrems.append(lr)
        npr_y = iy
    else:
        npr_y = E.nq
    # p >= Q0: komorki
    if lny > E.LQ0:
        a0 = max(lnz, E.LQ0)
        n = int(math.ceil(math.log(lny / E.LQ0) / math.log1p(DC)))
        g = E.LQ0 * (1 + DC) ** np.arange(n + 1)
        Ls = np.unique(np.concatenate([g[g < lny], [a0, lny]]))
        lo1, up1 = p_bounds(Ls)
        k0 = int(np.searchsorted(Ls, a0))
        Lc = Ls[k0:]; lo, up = lo1[k0:], up1[k0:]
        Lb = Lc[1:]
        lnT = np.min(-(sg[:, None] / 2) * (lnD - Lb[None, :]) + G[:, None], axis=0)
        if np.max(lnT) >= 0: return INF, INF, INF
        w = 2 / -np.expm1(lnT)                     # niemalejace w ln p
        # Abel: sum_i w_i (P_i - P_{i-1}) = w_n P_n - sum_{i<n} (w_{i+1} - w_i) P_i - w_1 P_0
        dw = np.diff(w)
        main += float(w[-1] * up[-1] - np.sum(dw * lo[1:-1]) - w[0] * lo[0])
        La = Lc[:-1]
        lr = LN3 + np.maximum(0.0, np.min(tau[:, None] * (lnD - La[None, :]) + Pi[:, None], axis=0))
        with np.errstate(over="ignore"):
            cnt = np.exp(np.minimum(E.lncnt_up(Lb), 700)) - E.cnt_lo(La)
        lnrems.append(lr + np.log(np.maximum(cnt, 1e-300)))
        npr_y = E.nq + math.exp(min(float(E.lncnt_up(lny)), 700))
    rem = 0.0
    if lnrems:
        allr = np.concatenate(lnrems)
        rem = math.exp(min(float(np.logaddexp.reduce(allr)) - lnX - lnVz_low, 700))
    # nu >= 2: [2/(z-1) + 3 nu_max pi(y)/X]/V(z), w logarytmach
    numax = math.floor((Lwin(lnm_hi) / 2 + 1e-12) / lnz)
    if lny > E.LQ0: lnpy = float(np.logaddexp(math.log(E.nq), float(E.lncnt_up(lny))))
    else: lnpy = math.log(max(npr_y, 1))
    # sum_{p >= z} 2/(p(p-1)) po liczbach pierwszych: dokladnie do Q0, dalej <= 2/(Q0 - 1)
    if lnz < E.LQ0:
        iz2 = int(np.searchsorted(E.qr, math.exp(lnz)))
        sp = float(INV2[-1] - INV2[iz2]) + 2 / (E.Q0 - 1)
    else:
        sp = 2 / math.expm1(min(lnz, 700))
    t1 = math.exp(math.log(sp) - lnVz_low)
    t2 = math.exp(min(math.log(3 * max(numax, 1)) + lnpy - lnX - lnVz_low, 700))
    e2 = t1 + t2
    return main, rem, e2


def Lwin(lnm_hi):
    """ln((m+l)(m+l+2)) z gory, l = sqrt(m)/4."""
    return 2 * lnm_hi + 2 * math.log1p(0.25 * math.exp(-0.5 * lnm_hi) + 2 * math.exp(-lnm_hi))


TH2 = np.array([0.5, 0.6, 0.7, 0.8, 0.85, 0.9, 0.95])

def check(r, h, a, lnm_lo, lnm_hi, lowc=None, th2s=TH2):
    """Czy regula Omega(n) + Omega(n+2) <= r przechodzi na [m_lo, m_hi] przy danych h, a (ln z = (ln 2 + ln m_hi)/a)."""
    R = r - h
    if R < 0: return None
    lnz = (E.LN2 + lnm_hi) / a
    L = Lwin(lnm_hi)
    lny = (L - h * lnz) / (R + 1) * (1 + 1e-9)
    if lowc is not None and lnz in lowc: lo = lowc[lnz]
    else:
        lo = lower(lnz, lnm_lo)
        if lowc is not None: lowc[lnz] = lo
    S, th1, lnX, lnVz_low = lo
    best = None
    for th2 in th2s:
        mn, rm, e2 = upper(lnz, lny, lnX, lnVz_low, th2, lnm_hi)
        val = S - (mn + rm + e2) / (h + 1)
        if best is None or val > best["W"]:
            best = {"W": val, "S": S, "theta1": th1, "theta2": float(th2), "U_main": mn, "U_rem": rm, "E2": e2,
                    "lnz": lnz, "lny": lny, "z_over_lnm": lnz / lnm_hi, "y_over_lnm": lny / lnm_hi}
    best.update(r=r, h=h, a=a, ok=bool(best["W"] > 0))
    return best


HS = range(1, 12)
AS = [12.0, 14.0, 16.0, 18.0, 20.0, 22.0, 24.0, 28.0, 32.0, 40.0]

def rmin(lnm_lo, lnm_hi, rs=range(8, 31)):
    """Najmniejsze r, dla ktorego jakis (h, a) z siatki daje W > 0 na [m_lo, m_hi]; zwraca slownik z najlepszym W dla tego r."""
    lowc = {}
    tried = {}
    for r in rs:
        best = None
        for a in AS:
            for h in HS:
                if h > r: continue
                c = check(r, h, a, lnm_lo, lnm_hi, lowc)
                if c is None: continue
                if best is None or c["W"] > best["W"]: best = c
        tried[r] = best["W"] if best else None
        if best is not None and best["ok"]:
            best["tried"] = tried
            return best
    return {"ok": False, "tried": tried}

PLAN = [(5, 48.0), (5, 40.0), (5, 56.0), (4, 40.0), (6, 48.0), (5, 32.0), (4, 28.0), (5, 64.0)]

if __name__ == "__main__":
    if sys.argv[1] == "run":
        r = int(sys.argv[2]); ivs = json.load(open(sys.argv[3]))
        part, npart = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
        rows = []
        for i in range(part, len(ivs), npart):
            a, b = ivs[i]; t1 = time.time()
            lowc = {}; best = None
            for h, aa in PLAN:
                c = check(r, h, aa, a * E.LN10, b * E.LN10, lowc)
                if best is None or c["W"] > best["W"]: best = c
                if c["ok"]: break
            rows.append({"i": i, "log10m_lo": a, "log10m_hi": b, **{k: v for k, v in best.items()}})
            print(r, i, a, b, "W=%.4f h=%d a=%g ok=%s %.1fs" % (best["W"], best["h"], best["a"], best["ok"], time.time() - t1), flush=True)
        json.dump({"r": r, "rows": rows}, open(sys.argv[4], "w"), default=float)
        sys.exit(0)
    if sys.argv[1] == "scan":
        for lm in sys.argv[2:]:
            lm = float(lm); lnm = lm * E.LN10
            t1 = time.time()
            b = rmin(lnm, lnm + 0.25 * E.LN10)
            if b.get("ok"):
                print("log10m=%g r_min=%d W=%.4f h=%d a=%g S=%.4f U=%.4f rem=%.2e E2=%.2e th1=%s th2=%s zy=%.4f,%.4f (%.0fs) tried=%s" %
                      (lm, b["r"], b["W"], b["h"], b["a"], b["S"], b["U_main"], b["U_rem"], b["E2"], b["theta1"], b["theta2"],
                       b["z_over_lnm"], b["y_over_lnm"], time.time() - t1, {k: (round(v, 3) if v is not None else None) for k, v in b["tried"].items()}), flush=True)
            else:
                print("log10m=%g brak r <= 30 (%.0fs)" % (lm, time.time() - t1), flush=True)
