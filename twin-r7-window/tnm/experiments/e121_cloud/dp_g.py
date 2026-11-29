"""E121 (D8): dokladniejsze G zamiast Rankina. Dla wag g(d) = prod_{q|d} 2/(q-2) (d | P(p), q nieparzyste pierwsze < p)
g(d) V(p) jest rozkladem prawdopodobienstwa: kazda q < p wchodzi do d niezaleznie z prawdopodobienstwem 2/q. Zatem
  G_p(xi) V(p) = P( sum_{q<p} B_q ln q < ln xi ),  B_q ~ Bernoulli(2/q) niezalezne.
Licze to programowaniem dynamicznym na siatce h: ln q zaokraglam W GORE do wielokrotnosci h (S_up >= S, wiec
P(S_up < L) <= P(S < L): dolne oszacowanie). Masa powyzej L_max jest odrzucana (nie wraca ponizej). Zapisuje dystrybuanty
w punktach kontrolnych p_c (stan po wszystkich q < p_c); dla p <= p_c dystrybuanta w p_c jest dolnym oszacowaniem
(wiecej skladnikow = wieksza suma). Blad zaokraglen float64: kombinacje wypukle, odejmuje 1e-9.
Uzycie: dp_g.py wynik.npz"""
import math, sys, time
import numpy as np

Q0 = 10 ** 7; H = 0.01; LMAX = 160.0
NB = int(math.ceil(LMAX / H)) + 1
s = np.ones(Q0 + 1, bool); s[:2] = False
for i in range(2, int(Q0 ** 0.5) + 1):
    if s[i]: s[i * i::i] = False
qr = np.nonzero(s)[0][1:]            # nieparzyste liczby pierwsze < Q0
# punkty kontrolne: wszystkie liczby pierwsze do 200, potem co ~2% (najmniejsza liczba pierwsza >= kolejnego progu), oraz Q0
cps = [int(q) for q in qr if q <= 200]
x = 200.0
while x < Q0:
    x *= 1.02
    i = int(np.searchsorted(qr, x))
    if i < len(qr) and qr[i] > cps[-1]: cps.append(int(qr[i]))
cps.append(Q0)
cps = sorted(set(cps))
dp = np.zeros(NB); dp[0] = 1.0
out = np.empty((len(cps), NB), dtype=np.float64)
ci = 0; t0 = time.time()
for q in qr.tolist() + [Q0 + 1]:
    while ci < len(cps) and cps[ci] <= q:      # stan = q' < cps[ci], wszystkie q' < q dodane
        out[ci] = np.cumsum(dp) - 1e-9
        ci += 1
    if q > Q0: break
    a = 2.0 / q; v = int(math.ceil(math.log(q) / H + 1e-9))   # zapas na blad math.log
    new = (1 - a) * dp
    new[v:] += a * dp[:-v]
    dp = new
np.savez_compressed(sys.argv[1], cps=np.array(cps, dtype=np.int64), cdf=out.astype(np.float64), H=H, LMAX=LMAX)
print("punkty kontrolne", len(cps), "czas %.0fs" % (time.time() - t0), "P(S < 20) przy Q0:", out[-1][int(20 / H) - 1])
