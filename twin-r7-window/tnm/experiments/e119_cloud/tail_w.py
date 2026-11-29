"""E119 (D10): ogon sita wazonego dla m >= m* (jak tail_rig.py z E116): jedno oszacowanie dla wszystkich m z ln z >= L*,
z = (2m)^(1/a) (a calkowite, k = a - 1 w tail_rig), y = z^(t_y), t_y <= (2a - h)/(R + 1) (1 + 1e-9) + 1e-6.
  W/(X V(z)) >= S_dol - [U + reszty + E2]/(h + 1),
S_dol z tail_rig.tail(a - 1, theta1, L*) (Rankin);
U = sum_{z<=p<y} (2/p)/(1 - T_p): komorki w t = ln p/ln z na [1, t_y], ln T_p <= -(c/2)(theta rho* - t) + EXG(c/L*) + 2 (Ein(c) + bledy)
(sigma = c/ln z, iloczyn po q < z), sum_{p w komorce} 1/p <= ln(t_b/t_a) + 0.2/(t_a L*)^3 + 0.2/(t_b L*)^3 + 0.2 (1 + 1/(t_a L*)) ln(t_b/t_a)/(t_a L*)^2.
Reszty: 2 max(1, (D/p) prod_{q<z} (1 + 6/q)) po p < y; E2 = [2/(z-1) + 3 nu_max pi(y)/X]/V(z). Te wyrazy maleja z m
(sprawdzane warunki monotonicznosci jak w tail_rig), wiec biore wartosc przy L*.
Uzycie: tail_w.py r h a log10m* wynik.json"""
import json, math, sys
import numpy as np
ARGV = list(sys.argv); sys.argv = ["x"]
sys.path.insert(0, "/home/user/mmm/tnm/experiments/e116_cloud")
import tail_rig as TR
from explicit_rig import LQ0, LN2, LN8, EXR, ETA, lnV, nq, Q0

def lnT_z(c, t, thrho, Lstar):
    """ln T dla p = z^t z iloczynem po q < z (nie q < p), sigma = c/ln z, ln z >= L*: -(c/2)(theta rho - t) + ln prod."""
    Lh = max(Lstar / 2, LQ0)
    err = (ETA * np.expm1(np.minimum(c, 700)) / Lstar ** 3 + ETA * np.expm1(c / Lstar * LQ0) / LQ0 ** 3
           + 0.2 * (1 + c / Lstar + 1 / LQ0) * (TR.Ein(c / 2) / LQ0 ** 2 + (TR.Ein(c) - TR.Ein(c / 2)) / Lh ** 2))
    return -(c / 2) * (thrho - t) + TR.EXG_up(c / Lstar) + 2 * (TR.Ein(c) + err)

def U_tail(a, h, R, theta2, Lstar, ratio=1.002):
    k = a - 1
    ell = a * Lstar - LN2
    rho = a * (0.5 * ell - LN8 + math.log1p(-4 * math.exp(-0.5 * ell))) / (LN2 + ell)   # ln X/ln z przy m*, rosnie z m
    thrho = theta2 * rho
    ty = (2 * a - h) / (R + 1) * (1 + 1e-9) + 1e-6
    if ty <= 1: return {"U": 0.0, "ty": ty}
    if thrho <= ty: return {"U": math.inf, "why": "D <= y"}
    n = int(math.ceil(math.log(ty) / math.log(ratio)))
    t = ratio ** np.arange(n + 1); t[-1] = ty; t = np.minimum(t, ty)
    U = 0.0; err = 0.0; wmax = 0.0
    for j in range(n):
        lnT = float(np.min(lnT_z(TR.CG, t[j + 1], thrho, Lstar)))
        if lnT >= 0: return {"U": math.inf, "why": "T >= 1 przy t = %.3f" % t[j + 1]}
        w = 2 / -math.expm1(lnT)
        La, Lb = t[j] * Lstar, t[j + 1] * Lstar
        dl = math.log(t[j + 1] / t[j])
        e = 0.2 / La ** 3 + 0.2 / Lb ** 3 + 0.2 * (1 + 1 / La) * dl / La ** 2
        U += w * (dl + e)
    # reszty i E2 przy L* (maleja z m)
    lnz = Lstar; lnX = rho * Lstar; lnD = thrho * Lstar; lny = ty * Lstar
    K = TR.K
    eS = ETA / LQ0 ** 3 * 2 + 0.1 * (1 + 1 / LQ0) / LQ0 ** 2
    lnVz_low = lnV[nq] - K * (math.log(Lstar / LQ0) + eS)
    lnPi1 = EXR[-1] + 6 * (math.log(Lstar / LQ0) + eS)         # ln prod_{q<z} (1 + 6/q)
    # sum_{z<=p<y} D/p <= D (ln t_y + bledy) ; liczba p < y <= y (trywialnie)
    lnsum = lnD + math.log(math.log(ty) + 0.01) + lnPi1
    lnrem = math.log(2) + float(np.logaddexp(lny, lnsum))
    rem = math.exp(min(700, lnrem - lnX - lnVz_low))
    numax = math.floor(2 * a + 1)
    E2 = (2 / math.expm1(lnz) + 3 * numax * math.exp(min(700, lny - lnX))) * math.exp(-lnVz_low)
    # monotonicznosc: rem ~ D (ln z)^(6+K) / X i y/X maleja; E2 maleje
    mono = {"rem_D": (1 - theta2) * rho > (6 + K + 1) / Lstar, "rem_y": rho - ty > (K + 1) / Lstar}
    return {"U": U, "rem": rem, "E2": E2, "ty": ty, "rho": rho, "thrho": thrho, "mono": mono}

def tail_w(r, h, a, log10m, theta1s=(0.85, 0.9, 0.95), theta2s=(0.8, 0.85, 0.9, 0.95)):
    Lstar = TR.Lstar_of(a - 1, log10m)
    R = r - h
    best_low = None
    for th1 in theta1s:
        lo = TR.tail(a - 1, th1, Lstar)
        if lo.get("ok"):
            v = lo["val"]
            if best_low is None or v > best_low[0]: best_low = (v, th1, lo)
    if best_low is None: return {"ok": False, "why": "dolne oszacowanie nie przechodzi"}
    best = None
    for th2 in theta2s:
        u = U_tail(a, h, R, th2, Lstar)
        if not math.isfinite(u["U"]): continue
        if not all(u["mono"].values()): continue
        W = best_low[0] - (u["U"] + u["rem"] + u["E2"]) / (h + 1)
        if best is None or W > best["W"]:
            best = {"W": W, "S_low": best_low[0], "theta1": best_low[1], "theta2": th2, **u}
    if best is None: return {"ok": False, "why": "gorne oszacowanie nie przechodzi"}
    best.update(ok=bool(best["W"] > 0), r=r, h=h, a=a, log10m_star=log10m, Lstar=Lstar)
    return best

if __name__ == "__main__":
    r, h, a, lm = int(ARGV[1]), int(ARGV[2]), int(ARGV[3]), float(ARGV[4])
    res = tail_w(r, h, a, lm)
    print(json.dumps(res, indent=1, default=float))
    if len(ARGV) > 5: json.dump(res, open(ARGV[5], "w"), indent=1, default=float)
