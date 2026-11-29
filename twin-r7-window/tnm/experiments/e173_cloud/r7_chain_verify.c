/* E173 / D1d: niezalezna weryfikacja lancucha z r7_chain.c (inny kod, inne bazy Millera-Rabina).
   Sprawdza: n_0 nieparzyste, 242 < n_0, 16 (n_0 - 242)^2 <= 242; kolejne: n_{j+1} > n_j, nieparzyste,
   16 (n_{j+1} - n_j)^2 <= n_j; Omega(n_j) + Omega(n_j + 2) <= 7 (rozklad: dzielenie probne liczbami pierwszymi do pierwiastka
   szesciennego, reszta: 1, pierwsza (MR z 7 bazami Jaeschkego/Sinclaira, deterministyczny dla n < 2^64) albo 2 czynniki);
   ostatnie n >= M_END. Wtedy kazde m z [242, n_ostatnie) ma w W(m) dobre nieparzyste n.
   Uzycie: r7_chain_verify lancuch.bin M_END */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mm(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 pm(u64 a, u64 e, u64 m) { u64 r = 1 % m; a %= m; while (e) { if (e & 1) r = mm(r, a, m); a = mm(a, a, m); e >>= 1; } return r; }
static int prime64(u64 n) {
    static const u64 B[7] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    if (n < 2) return 0; if (n % 2 == 0) return n == 2; if (n % 3 == 0) return n == 3;
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 7; i++) {
        u64 a = B[i] % n; if (a == 0) continue;
        u64 x = pm(a, d, n); if (x == 1 || x == n - 1) continue;
        int ok = 0; for (int r = 1; r < s; r++) { x = mm(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
static u64 *P; static int NP;
static int Omega(u64 n) {
    int o = 0;
    for (int k = 0; k < NP; k++) {
        u64 p = P[k]; if ((u128)p * p * p > n) break;
        while (n % p == 0) { n /= p; o++; }
    }
    /* teraz kazdy czynnik pierwszy n jest > pierwiastka szesciennego z oryginalnej liczby >= ... wiec n ma 0, 1 albo 2 czynniki */
    if (n == 1) return o;
    return o + (prime64(n) ? 1 : 2);
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb"); u64 MEND = strtoull(argv[2], 0, 10);
    int lim = 200000; char *c = calloc(lim + 1, 1); P = malloc(sizeof(u64) * lim); NP = 0;
    for (int i = 2; i <= lim; i++) if (!c[i]) { P[NP++] = i; for (long j = (long)i * i; j <= lim; j += i) c[j] = 1; }
    u64 prev = 242, n, cnt = 0, bad = 0, sum = 0; int first = 1;
    while (fread(&n, 8, 1, f) == 1) {
        if (!(n & 1) || n <= prev || 16 * (u128)(n - prev) * (n - prev) > prev) { if (bad < 5) printf("ZLE okno: prev=%llu n=%llu\n", prev, n); bad++; }
        int s = Omega(n) + Omega(n + 2);
        if (s > 7) { if (bad < 5) printf("ZLE Omega: n=%llu suma=%d\n", n, s); bad++; }
        sum += n; cnt++; prev = n; first = 0;
    }
    (void)first;
    printf("weryfikacja: elementow=%llu bledow=%llu ostatnie=%llu >= M_END: %s suma_mod_2^64=%llu\n", cnt, bad, prev,
           prev >= MEND ? "tak" : "NIE", sum);
    return bad != 0 || prev < MEND;
}
