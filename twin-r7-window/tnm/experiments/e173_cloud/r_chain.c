/* E173 / O38: progi okna dla r = 2..7. Dla m w [M0, M_END) wylicza wszystkie m, dla ktorych okno W(m) = (m, m + sqrt(m)/4]
   (n z m < n, 16 (n - m)^2 <= m) NIE zawiera nieparzystego n z Omega(n) + Omega(n+2) <= r ("zle m").
   Lancuch jak r7_chain.c: z m_j biore najwieksze dobre nieparzyste n_j w W(m_j); wtedy kazde m z [m_j, n_j) jest dobre
   (16 (n_j - m)^2 <= 16 (n_j - m_j)^2 <= m_j <= m), wiec m_{j+1} = n_j. Gdy W(m_j) nie ma dobrego n, m_j jest zle i
   m_{j+1} = m_j + 1. Kazde m < M_END jest wiec albo pokryte, albo sprawdzone wprost.
   Omega: sito blokowe liczbami pierwszymi do (n+2)^(1/3), reszta: 1 albo pierwsza (Miller-Rabin, 12 baz, deterministyczny
   dla n < 3.3e24) albo 2 czynniki. Uzycie: r_chain r M0 M_END   (wypisuje liczbe zlych m, ostatnie zle m, kroki) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) { u64 r = 1; a %= m; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }
static int is_prime(u64 n) {
    static const u64 B[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) { if (n % B[i] == 0) return n == B[i]; }
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u64 x = powmod(B[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0; for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
static u64 icbrt(u64 n) { u64 c = (u64)cbrtl((long double)n); while ((u128)(c + 1) * (c + 1) * (c + 1) <= n) c++; while ((u128)c * c * c > n) c--; return c; }
static u64 isqrt_(u64 n) { u64 r = (u64)sqrtl((long double)n); while ((u128)(r + 1) * (r + 1) <= n) r++; while ((u128)r * r > n) r--; return r; }
#define K 64
static u64 PR[400000]; static int NP = 0;
static u64 rem_[K + 3]; static int om_[K + 3]; static char done_[K + 3];
static void omega_block(u64 B0, int len) {
    u64 top = B0 + len - 1, c = icbrt(top);
    for (int i = 0; i < len; i++) { rem_[i] = B0 + i; om_[i] = 0; done_[i] = 0; }
    for (int k = 0; k < NP && PR[k] <= c; k++) {
        u64 p = PR[k], st = ((B0 + p - 1) / p) * p;
        for (u64 x = st; x <= top; x += p) { int i = (int)(x - B0); u64 r = rem_[i]; do { r /= p; om_[i]++; } while (r % p == 0); rem_[i] = r; }
    }
}
static int om_full(int i) {
    if (!done_[i]) { u64 r = rem_[i]; if (r > 1) om_[i] += is_prime(r) ? 1 : 2; done_[i] = 1; }
    return om_[i];
}
int main(int argc, char **argv) {
    int R = atoi(argv[1]); u64 M0 = strtoull(argv[2], 0, 10), MEND = strtoull(argv[3], 0, 10);
    u64 lim = icbrt(MEND + (MEND >> 1)) + 10;
    char *c = calloc(lim + 1, 1);
    for (u64 i = 2; i <= lim; i++) if (!c[i]) { PR[NP++] = i; for (u64 j = i * i; j <= lim; j += i) c[j] = 1; }
    u64 m = M0, steps = 0, nbad = 0, lastbad = 0, sum = 0; u64 dec_bad[30] = {0};
    while (m < MEND) {
        u64 top = m + isqrt_(m / 16);
        while (top > m && 16 * (u128)(top - m) * (top - m) > m) top--;
        while (16 * (u128)(top + 1 - m) * (top + 1 - m) <= m) top++;
        u64 found = 0; u64 hi = top;
        while (!found && hi > m) {
            u64 lo = hi > m + K ? hi - K + 1 : m + 1;
            int len = (int)(hi - lo + 3);
            omega_block(lo, len);
            for (u64 n = hi; n >= lo && n > m; n--) {
                if (!(n & 1)) continue;
                int i = (int)(n - lo);
                int a = om_full(i);
                if (a <= R - 1 && a + om_full(i + 2) <= R) { found = n; break; }
            }
            hi = lo - 1;
        }
        steps++;
        if (!found) { nbad++; lastbad = m; int d = 0; u64 t = m; while (t >= 10) { t /= 10; d++; } dec_bad[d]++; m = m + 1; continue; }
        sum += found; m = found;
    }
    printf("r=%d M0=%llu M_END=%llu kroki=%llu zle_m=%llu ostatnie_zle_m=%llu suma=%llu\n", R, M0, MEND, steps, nbad, lastbad, sum);
    printf("zle m wg liczby cyfr-1:"); for (int d = 0; d < 20; d++) if (dec_bad[d]) printf(" 1e%d:%llu", d, dec_bad[d]); printf("\n");
    return 0;
}
