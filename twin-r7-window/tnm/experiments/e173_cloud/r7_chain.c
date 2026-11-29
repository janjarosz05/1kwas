/* E173 / D1d: lancuch-swiadectwo reguly r = 7 na malym zakresie, niezalezny od tablic rekordowych luk OEIS.
   Teza: dla kazdego m w [242, M_END) okno W(m) = (m, m + sqrt(m)/4] (calkowite n z m < n, 16 (n - m)^2 <= m) zawiera
   nieparzyste n z Omega(n) + Omega(n+2) <= 7.
   Konstrukcja: m_0 = 242; dla m_j szukam od gory okna W(m_j) w dol nieparzystego dobrego n_j. Wtedy kazde m z [m_j, n_j)
   ma n_j w W(m): m < n_j i 16 (n_j - m)^2 <= 16 (n_j - m_j)^2 <= m_j <= m. Nastepnie m_{j+1} = n_j. Konczy, gdy m_j >= M_END.
   Omega: sito blokowe liczbami pierwszymi p <= (n+2)^(1/3); reszta r > 1 ma wszystkie czynniki > (n+2)^(1/3), wiec 1 lub 2
   czynniki: Omega(r) = 1, gdy r pierwsza (Miller-Rabin z 12 pierwszymi bazami, deterministyczny dla n < 3.3e24), inaczej 2.
   Zapisuje lancuch (u64 little-endian) do pliku, jesli podany.  Uzycie: r7_chain M_END [lancuch.bin] */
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
#define K 24
static u64 PR[200000]; static int NP = 0;
static u64 rem_[K + 3]; static int om_[K + 3]; static char done_[K + 3];
/* Omega dla wszystkich liczb z [B0, B0 + len) */
static void omega_block(u64 B0, int len) {
    u64 top = B0 + len - 1, c = icbrt(top);
    for (int i = 0; i < len; i++) { rem_[i] = B0 + i; om_[i] = 0; }
    for (int k = 0; k < NP && PR[k] <= c; k++) {
        u64 p = PR[k], st = ((B0 + p - 1) / p) * p;
        for (u64 x = st; x <= top; x += p) { int i = (int)(x - B0); u64 r = rem_[i]; do { r /= p; om_[i]++; } while (r % p == 0); rem_[i] = r; }
    }
    for (int i = 0; i < len; i++) done_[i] = 0;
}
/* Omega z reszta (leniwie: Miller-Rabin tylko dla sprawdzanych liczb) */
static int om_full(int i) {
    if (!done_[i]) { u64 r = rem_[i]; if (r > 1) om_[i] += is_prime(r) ? 1 : 2; done_[i] = 1; }
    return om_[i];
}
int main(int argc, char **argv) {
    u64 MEND = strtoull(argv[1], 0, 10);
    FILE *fo = argc > 2 ? fopen(argv[2], "wb") : NULL;
    u64 lim = icbrt(MEND + (MEND >> 1)) + 10;          /* zapas na gore okna */
    char *c = calloc(lim + 1, 1);
    for (u64 i = 2; i <= lim; i++) if (!c[i]) { PR[NP++] = i; for (u64 j = i * i; j <= lim; j += i) c[j] = 1; }
    u64 m = 242, steps = 0, cand = 0, sum = 0; double maxfrac = 0; u64 maxfrac_at = 0;
    while (m < MEND) {
        u64 top = m + isqrt_(m / 16);                 /* najwieksze n z 16 (n - m)^2 <= m: n - m <= floor(sqrt(m/16)) */
        while (16 * (u128)(top - m) * (top - m) > m) top--;
        while (16 * (u128)(top + 1 - m) * (top + 1 - m) <= m) top++;
        u64 found = 0; u64 hi = top;
        while (!found && hi > m) {
            u64 lo = hi > m + K ? hi - K + 1 : m + 1;  /* blok [lo, hi], potrzebne tez hi + 1, hi + 2 */
            int len = (int)(hi - lo + 3);
            omega_block(lo, len);
            for (u64 n = hi; n >= lo && n > m; n--) {
                if (!(n & 1)) continue;
                cand++;
                int i = (int)(n - lo);
                if (om_full(i) <= 6 && om_full(i) + om_full(i + 2) <= 7) { found = n; break; }
            }
            hi = lo - 1;
        }
        if (!found) { printf("BRAK dobrego n w W(%llu)\n", m); return 1; }
        double frac = (double)(found - m) / (double)(top - m > 0 ? top - m : 1);
        if (m > 1000000 && (top - found) > maxfrac) { maxfrac = (double)(top - found); maxfrac_at = m; }
        if (fo) fwrite(&found, 8, 1, fo);
        sum += found; steps++; m = found;
        (void)frac;
    }
    if (fo) fclose(fo);
    printf("M_END=%llu kroki=%llu kandydaci=%llu ostatnie_n=%llu suma_mod_2^64=%llu max_odstep_od_gory(m>1e6)=%.0f przy m=%llu\n",
           MEND, steps, cand, m, sum, maxfrac, maxfrac_at);
    return 0;
}
