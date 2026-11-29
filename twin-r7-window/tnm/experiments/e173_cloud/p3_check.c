/* E173, wniosek 3: dla m w [1, M) czy (m, m + 2 + sqrt(m)/4] zawiera t z Omega(t) <= 3 (oraz czy W(m) u (W(m) + 2) zawiera).
   Omega przez sito z dzieleniem; dla m >= 242 wynika z twierdzenia 1 (min(Omega(n), Omega(n+2)) <= 3). Uzycie: p3_check M */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc, char **argv) {
    long M = atol(argv[1]);
    long N = M + 2 + (long)(sqrt((double)M) / 4) + 10;
    unsigned char *om = calloc(N + 1, 1); long *rem = malloc((N + 1) * sizeof(long));
    for (long i = 0; i <= N; i++) rem[i] = i;
    for (long p = 2; p <= N; p++) {
        if (rem[p] == p && om[p] == 0) { /* p prime: not yet divided */
            for (long x = p; x <= N; x += p) { while (rem[x] % p == 0) { rem[x] /= p; om[x]++; } }
        }
    }
    long bad_int = 0, bad_W = 0, firstW = -1, lastW = -1;
    for (long m = 1; m < M; m++) {
        int ok = 0;
        for (long t = m + 1; ; t++) {
            long d = t - 2 - m; if (d > 0 && 16 * d * d > m) break;
            if (om[t] <= 3) { ok = 1; break; }
        }
        if (!ok) { bad_int++; if (bad_int < 10) printf("interval fails at m=%ld\n", m); }
        int okW = 0;
        for (long n = m + 1; 16 * (n - m) * (n - m) <= m; n++) if (om[n] <= 3 || om[n + 2] <= 3) { okW = 1; break; }
        if (!okW) { bad_W++; if (firstW < 0) firstW = m; lastW = m; }
    }
    printf("M=%ld: (m, m+2+sqrt(m)/4] without Omega<=3: %ld; W(m)u(W(m)+2) without: %ld (first %ld, last %ld)\n", M, bad_int, bad_W, firstW, lastW);
    return 0;
}
