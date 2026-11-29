"""E173, wniosek 2: dla k w [1, K) czy miedzy k^2 a (k+1)^2 jest nieparzyste n z k^2 < n < n + 2 < (k+1)^2 i
Omega(n) + Omega(n+2) <= r, dla r = 2..7 (r = 2: para blizniacza; porownanie z OEIS A091592).
Uzycie: squares_check.py K wynik.json"""
import json, sys
import numpy as np
K = int(sys.argv[1]); N = (K + 1) ** 2 + 10
spf = np.zeros(N + 1, dtype=np.int64)
for p in range(2, int(N ** 0.5) + 1):
    if spf[p] == 0:
        blk = spf[p * p::p]; blk[blk == 0] = p
Om = np.zeros(N + 1, dtype=np.int16)
for n in range(2, N + 1):
    p = spf[n]
    Om[n] = 1 if p == 0 else Om[n // p] + 1
res = {}
for r in range(2, 8):
    bad = []
    for k in range(1, K):
        ns = np.arange(k * k + 1, (k + 1) ** 2 - 2)
        ns = ns[ns % 2 == 1]
        if not np.any(Om[ns] + Om[ns + 2] <= r): bad.append(k)
    res[str(r)] = {"k_bez_pary": bad, "liczba": len(bad)}
    print(r, len(bad), bad[:15])
out = {"opis": "E173 wniosek 2: k w [1, %d) bez nieparzystego n, k^2 < n < n+2 < (k+1)^2, Omega(n)+Omega(n+2) <= r" % K,
       "K": K, "wyniki": res, "A091592": [1, 9, 19, 26, 27, 30, 34, 39, 49, 53, 77, 122]}
json.dump(out, open(sys.argv[2], "w"), indent=1)
