"""E173 / D36 (D2 z 29.11): scisle dolne oszacowanie tablicy dp_g.npz z E121.

Model (jak e121_cloud/dp_g.py): S = sum_{q<c} B_q ln q, B_q ~ Bernoulli(2/q) niezalezne (q nieparzyste pierwsze),
S_up = sum B_q v_q H z v_q = ceil(ln q / H) (S_up >= S), wiec P(S_up <= kH) <= P(S <= kH). Tablica dp_g.npz zapisuje
w punktach kontrolnych c dystrybuante DP liczona float64 z zaokragleniem do najblizszej, minus 1e-9. Odbiorcy (E121, E124,
E165, E172, E145) biora ja za dolne oszacowanie P(S <= kH); do tej pory opieralo sie to na szacunku bledu (< 4e-10, E124).

Tutaj ten sam DP liczony z zaokragleniem w dol: kazdy iloczyn i kazda suma liczb nieujemnych jest przesuwana o jedno ulp
w strone zera (np.nextafter(x, 0)); przy zaokragleniu do najblizszej daje to wartosc <= dokladnej (takze dla liczb
podnormalnych i przy niedomiarze do zera). Wspolczynniki: a_lo <= 2/q, b_lo <= (q-2)/q (dzielenie liczb calkowitych < 2^53
jest poprawnie zaokraglone, potem jedno ulp w dol). Odwzorowanie DP ma wspolczynniki nieujemne, wiec przez indukcje
dp_lo <= dp_dokladne po wspolrzednych. Masa powyzej LMAX nie wraca (wartosci tylko rosna), wiec obciecie nie zmienia
dystrybuanty na siatce 0..NB-1. Sumy czesciowe: dowolna kolejnosc dodawania n liczb nieujemnych daje blad
<= gamma_{n-1} * suma <= gamma_{NB-1} (bo sum dp_lo <= 1), gamma_n = n u / (1 - n u), u = 2^-53; odejmuje 2e-12 > gamma.
v_q: ceil(fl(ln q)/H + 1e-9) >= ln q / H, bo blad fl(ln q)/H < 1e-12 (dla q < 1e7, ln q < 16.2).
H: odbiorcy uzywaja tej samej liczby float H; S_up liczone z v_q * H, gdzie H = fl(0.01); skoro v_q H >= ln q z zapasem
1e-9 * H, rozroznienie 0.01 / fl(0.01) (wzglednie 2e-17) jest bez znaczenia.

Wynik: dla kazdego punktu kontrolnego i kazdego k sprawdzam zapisane <= scisle dolne. Zapisuje scisla tablice (npz) oraz
podsumowanie (json): max(zapisane - scisle), min zapasu, najgorszy punkt.
Uzycie: dp_g_rig.py dp_g.npz scisla.npz podsumowanie.json"""
import json, math, sys, time
import numpy as np

src, out_npz, out_json = sys.argv[1], sys.argv[2], sys.argv[3]
Q0 = 10 ** 7; H = 0.01; LMAX = 160.0
NB = int(math.ceil(LMAX / H)) + 1
s = np.ones(Q0 + 1, bool); s[:2] = False
for i in range(2, int(Q0 ** 0.5) + 1):
    if s[i]: s[i * i::i] = False
qr = np.nonzero(s)[0][1:]
cps = [int(q) for q in qr if q <= 200]
x = 200.0
while x < Q0:
    x *= 1.02
    i = int(np.searchsorted(qr, x))
    if i < len(qr) and qr[i] > cps[-1]: cps.append(int(qr[i]))
cps.append(Q0)
cps = sorted(set(cps))

D = np.load(src)
assert float(D["H"]) == H and float(D["LMAX"]) == LMAX
assert np.array_equal(D["cps"], np.array(cps, dtype=np.int64)), "inne punkty kontrolne"
ST = D["cdf"]
assert ST.shape == (len(cps), NB)

u = 2.0 ** -53
gam = (NB - 1) * u / (1 - (NB - 1) * u)
CSUB = 2e-12
assert CSUB > gam * (1 + 1e-6)

dp = np.zeros(NB); dp[0] = 1.0
tmp = np.empty(NB); sh = np.empty(NB)
rig = np.empty((len(cps), NB))
worst = {"diff": -np.inf}; min_margin = np.inf; max_float_gap = 0.0
ci = 0; t0 = time.time()
for q in qr.tolist() + [Q0 + 1]:
    while ci < len(cps) and cps[ci] <= q:
        cs = np.cumsum(dp)
        lo = cs - CSUB                      # fl(cs - 2e-12) <= cs - 1.8e-12 <= dokladna suma czesciowa dp_lo
        lo = np.maximum(lo, 0.0)            # P >= 0
        rig[ci] = lo
        d = ST[ci] - lo
        j = int(np.argmax(d))
        if d[j] > worst["diff"]:
            worst = {"diff": float(d[j]), "c": int(cps[ci]), "k": j, "stored": float(ST[ci, j]), "rig": float(lo[j])}
        min_margin = min(min_margin, float(-d.max()))
        max_float_gap = max(max_float_gap, float(np.abs(ST[ci] + 1e-9 - cs).max()))
        ci += 1
    if q > Q0: break
    a_lo = np.nextafter(2.0 / q, 0.0)
    b_lo = np.nextafter((q - 2) / q, 0.0)
    v = int(math.ceil(math.log(q) / H + 1e-9))
    np.multiply(dp, b_lo, out=tmp); np.nextafter(tmp, 0.0, out=tmp)
    np.multiply(dp[:-v], a_lo, out=sh[:-v]); np.nextafter(sh[:-v], 0.0, out=sh[:-v])
    np.add(tmp[v:], sh[:-v], out=tmp[v:]); np.nextafter(tmp[v:], 0.0, out=tmp[v:])
    dp, tmp = tmp, dp
sec = time.time() - t0
np.savez_compressed(out_npz, cps=np.array(cps, dtype=np.int64), cdf=rig, H=H, LMAX=LMAX)
summ = {"opis": "D36: zapisane dp_g.npz <= scisle dolne oszacowanie (DP z zaokragleniem w dol)",
        "punkty_kontrolne": len(cps), "NB": NB, "liczby_pierwsze": int(len(qr)),
        "max_zapisane_minus_scisle": worst["diff"], "najgorszy": worst,
        "min_zapasu": min_margin, "max_|float_cdf - scisle_przed_odjeciem|": max_float_gap,
        "gamma_sumy": gam, "odjete_od_sum": CSUB, "masa_scisla_w_Q0": float(dp.sum()),
        "wynik": "OK" if worst["diff"] <= 0 else "NIE", "sekundy": round(sec, 1)}
json.dump(summ, open(out_json, "w"), indent=1)
print(json.dumps(summ, indent=1))
