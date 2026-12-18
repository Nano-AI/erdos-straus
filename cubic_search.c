// The nested test in three coordinates, for primes p = 1 mod 4.
//   g-view (nested_search.c): the least positive residue r of -p modulo 4g divides 4g+1.
//   a-view: k | p+a and 4a | p+k. The map (g,r) -> (a,k) = ((p+r)/(4g), r) is a bijection.
//   cubic:  h*k*a = p+k+a with h*k = 1 mod 4, where h = (4g+1)/k.
// Each hit gives 4/p = 1/(ga) + 1/(gac) + 1/(pgc) with c = (p+a)/k.
// Classical pairs (b,d): d | p+b and 4b | d+1 give p = 4Abc-b-c with A = (d+1)/(4b), c = (p+b)/d.
// T_m(p): some g and k | mg+1 with mg | p+k; complete for g <= (2p+1)/m (see tm_least).
//
// Build:  cc -O2 -pthread -o cubic_search cubic_search.c -lm
// Usage:  ./cubic_search selftest
//         ./cubic_search depth N            least a (nested) and least b (classical), p <= N
//         ./cubic_search count N [p ...]    number of g-view hits N(p) for p < N, and for each p given
//         ./cubic_search numer N            primes p < N failing T_m for m = 5..10
//         ./cubic_search least N            least g for every prime 1 mod 4 up to N
//         ./cubic_search census N [p ...]   N(p) for p < N with p mod 840 in {1,121,169,289,361,529}
//         ./cubic_search composite N        non-square n = 1 mod 4 below N failing the nested test
//         ./cubic_search parity N           parities of H*b*c = p+b+c, H = 3 mod 4, for p < N
//         ./cubic_search smooth [ABC [k]]   least a for primes 1 + L*t, L smooth; decide any with none <= 20000
// THREADS=k limits the number of threads.
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

// ---- primes: sp[n/2] for odd n <= L is the least prime factor of n, 0 when n is 1 or prime ----
static uint16_t *sp;
static u64 L;
static uint32_t base[1 << 16]; // odd primes up to sqrt(2L)
static int nbase;

static void (*job)(u64, u64);
static u64 job_hi, job_step;
static _Atomic u64 job_next;
static void *worker(void *u) {
    (void)u;
    for (u64 lo; (lo = atomic_fetch_add(&job_next, job_step)) < job_hi;)
        job(lo, lo + job_step < job_hi ? lo + job_step : job_hi);
    return 0;
}
// Runs f on [lo,hi) cut into pieces of length step, one thread per core (or $THREADS).
static void parallel(u64 lo, u64 hi, u64 step, void (*f)(u64, u64)) {
    pthread_t t[64];
    long n = getenv("THREADS") ? atol(getenv("THREADS")) : sysconf(_SC_NPROCESSORS_ONLN);
    if (n < 1) n = 1;
    if (n > 64) n = 64;
    job = f, job_hi = hi, job_step = step, job_next = lo;
    for (long i = 0; i < n; i++) pthread_create(&t[i], 0, worker, 0);
    for (long i = 0; i < n; i++) pthread_join(t[i], 0);
}

static void sieve_chunk(u64 lo, u64 hi) {
    for (int i = 0; i < nbase && (u64)base[i] * base[i] < hi; i++) {
        u64 q = base[i], s = q * q;
        if (s < lo) s = (lo + q - 1) / q * q;
        if (!(s & 1)) s += q;
        for (; s < hi; s += 2 * q)
            if (!sp[s >> 1]) sp[s >> 1] = q;
    }
}
static void build(u64 n) {
    if (n > 4000000000ULL) { fprintf(stderr, "limit 4e9\n"); exit(2); }
    L = n;
    u64 r = (u64)sqrt(2.0 * n) + 2;
    char *s = calloc(r + 1, 1);
    for (u64 i = 3; i <= r; i += 2)
        if (!s[i]) {
            base[nbase++] = i;
            for (u64 j = i * i; j <= r; j += 2 * i) s[j] = 1;
        }
    free(s);
    sp = calloc(L / 2 + 1, 2);
    parallel(0, L + 1, 1 << 22, sieve_chunk);
}
static int is_prime(u64 n) { return n == 2 || (n > 2 && (n & 1) && !sp[n >> 1]); }

static int factor(u64 n, u64 *pr, int *ex) {
    int c = 0;
    if (!(n & 1)) {
        pr[0] = 2, ex[0] = 0, c = 1;
        while (!(n & 1)) n >>= 1, ex[0]++;
    }
    while (n > 1) {
        u64 q = n;
        if (n <= L) {
            if (sp[n >> 1]) q = sp[n >> 1];
        } else // ponytail: trial division above the table; base reaches sqrt(2L), enough for n <= 2L
            for (int i = 0; i < nbase && (u64)base[i] * base[i] <= n; i++)
                if (n % base[i] == 0) { q = base[i]; break; }
        pr[c] = q, ex[c] = 0;
        while (n % q == 0) n /= q, ex[c]++;
        c++;
    }
    return c;
}
static int divisors(u64 n, u64 *d) {
    u64 pr[20];
    int ex[20], c = factor(n, pr, ex), nd = 1;
    d[0] = 1;
    for (int i = 0; i < c; i++) {
        int m = nd;
        u64 pw = 1;
        for (int e = 0; e < ex[i]; e++) {
            pw *= pr[i];
            for (int j = 0; j < m; j++) d[nd++] = d[j] * pw;
        }
    }
    return nd;
}

// ---- exact check of 4/p = 1/x + 1/y + 1/z ----
static _Atomic long wide; // checks that did not fit plain cross-multiplication
static u128 gcd128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b, b = t; }
    return a;
}
static int check_frac(u64 p, u64 x, u64 y, u64 z);
static int check(u64 p, u64 x, u64 y, u64 z) {
    if (!x || !y || !z) return 0;
    u128 xy, xz, yz, l, s, r;
    if (!__builtin_mul_overflow((u128)x, (u128)y, &xy) && !__builtin_mul_overflow(xy, (u128)z, &l) &&
        !__builtin_mul_overflow(l, (u128)4, &l) && !__builtin_mul_overflow((u128)x, (u128)z, &xz) &&
        !__builtin_mul_overflow((u128)y, (u128)z, &yz) && !__builtin_add_overflow(xy, xz, &s) &&
        !__builtin_add_overflow(s, yz, &s) && !__builtin_mul_overflow(s, (u128)p, &r))
        return l == r;
    wide++;
    return check_frac(p, x, y, z);
}
// 4/p - 1/x - 1/y in lowest terms must be 1/z; fits 128 bits while p*x*y does.
static int check_frac(u64 p, u64 x, u64 y, u64 z) {
    if (4 * (u128)x <= p) return 0;
    u128 n = 4 * (u128)x - p, d = (u128)p * x, g = gcd128(n, d);
    n /= g, d /= g;
    if (n * y <= d) return 0;
    n = n * y - d, d = d * y, g = gcd128(n, d);
    return n / g == 1 && d / g == z;
}
// The triple of an a-view pair; 1 if it checks.
static int check_pair(u64 p, u64 a, u64 k) {
    u64 g = (p + k) / (4 * a), c = (p + a) / k;
    return (p + k) % (4 * a) == 0 && (p + a) % k == 0 && check(p, g * a, g * a * c, p * g * c);
}
static int check_classical(u64 p, u64 b, u64 d) {
    u64 A = (d + 1) / (4 * b), c = (p + b) / d;
    return (d + 1) % (4 * b) == 0 && (p + b) % d == 0 && 4 * A * b * c - b - c == p &&
           check(p, A * b * c, A * b * p, A * c * p);
}

// ---- the tests ----
#define BCAP 5000
// Least a with a nested pair and least b <= cap with a classical pair (0 if none).
// a <= (p+1)/4 + 1 is complete: a = (p+k)/(4g) with k <= 4g+1.
static void depth(u64 p, u64 cap, u64 *a1, u64 *b1) {
    static _Thread_local u64 d[1 << 14];
    u64 amax = (p + 1) / 4 + 1;
    *a1 = *b1 = 0;
    for (u64 x = 1;; x++) {
        int na = !*a1 && x <= amax, nb = !*b1 && x <= cap;
        if (!na && !nb) return;
        int nd = divisors(p + x, d);
        for (int j = 0; j < nd; j++) {
            if (na && (p + d[j]) % (4 * x) == 0) *a1 = x;
            if (nb && (d[j] + 1) % (4 * x) == 0) *b1 = x;
        }
    }
}
// Least divisor k of p+a with 4a | p+k (the witness), 0 if none.
static u64 witness_a(u64 p, u64 a) {
    static _Thread_local u64 d[1 << 14];
    u64 best = 0;
    for (int j = 0, nd = divisors(p + a, d); j < nd; j++)
        if ((p + d[j]) % (4 * a) == 0 && (!best || d[j] < best)) best = d[j];
    return best;
}
static u64 witness_b(u64 p, u64 b) {
    static _Thread_local u64 d[1 << 14];
    u64 best = 0;
    for (int j = 0, nd = divisors(p + b, d); j < nd; j++)
        if ((d[j] + 1) % (4 * b) == 0 && (!best || d[j] < best)) best = d[j];
    return best;
}
// Number of g-view hits, 1 <= g <= (p+1)/2 (complete: a larger g needs 4g-p | p+1).
static u64 hits(u64 p) {
    u64 n = 0;
    for (u64 g = 1; 4 * g <= 2 * p + 2; g++) {
        u64 m = 4 * g, r = m - p % m;
        n += r != m && (m + 1) % r == 0;
    }
    return n;
}
// The same count for a prime p, faster: hits with g <= G directly, the rest as a-view pairs
// (a,k), which have a = (p+k)/(4g) <= p/(4G) + 2 when g > G.
static u64 hits_fast(u64 p, u64 G) {
    static _Thread_local u64 d[1 << 14];
    u64 n = 0;
    if (G < 1) G = 1;
    for (u64 g = 1; g <= G && 4 * g <= 2 * p + 2; g++) {
        u64 m = 4 * g, r = m - p % m;
        n += r != m && (m + 1) % r == 0;
    }
    for (u64 a = 1; a <= p / (4 * G) + 2; a++)
        for (int j = 0, nd = divisors(p + a, d); j < nd; j++)
            n += (p + d[j]) % (4 * a) == 0 && (p + d[j]) / (4 * a) > G;
    return n;
}
// Least g <= gmax passing T_m, 0 if none. k = r or r+mg; r+mg <= mg+1 only when r = 1, which
// already passes, so the least residue suffices. If mg > p+1 then k = mg-p must divide
// mg+1, hence p+1, so mg <= 2p+1: gmax = (2p+1)/m is complete.
static u64 tm_least(u64 p, u64 m, u64 gmax) {
    for (u64 g = 1; g <= gmax; g++) {
        u64 M = m * g, r = M - p % M;
        if (r != M && (M + 1) % r == 0) return g;
    }
    return 0;
}
static u64 least_classical_brute(u64 p, u64 bmax) {
    for (u64 b = 1; b <= bmax; b++)
        for (u64 d = 4 * b - 1; d <= p + b; d += 4 * b)
            if ((p + b) % d == 0) return b;
    return 0;
}

// ---- F4 arithmetic: Miller-Rabin and Pollard rho for n < 2^71 ----
static u128 mulmod(u128 a, u128 b, u128 n) {
    if (!(n >> 64)) return (u128)(u64)(a % n) * (u64)(b % n) % n;
    u128 r = 0; // n < 2^127: shift-and-add never overflows
    a %= n, b %= n;
    for (; b; b >>= 1) {
        if (b & 1) { r += a; if (r >= n) r -= n; }
        a <<= 1;
        if (a >= n) a -= n;
    }
    return r;
}
static u128 powmod(u128 a, u128 e, u128 n) {
    u128 r = 1;
    for (a %= n; e; e >>= 1, a = mulmod(a, a, n))
        if (e & 1) r = mulmod(r, a, n);
    return r;
}
static int is_prime128(u128 n) { // deterministic below 3.3e24 with these bases
    static const u64 B[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++)
        if (n % B[i] == 0) return n == B[i];
    u128 d = n - 1;
    int s = 0;
    while (!(d & 1)) d >>= 1, s++;
    for (int i = 0; i < 12; i++) {
        u128 x = powmod(B[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int r = 1;
        for (; r < s && (x = mulmod(x, x, n)) != n - 1; r++);
        if (r == s) return 0;
    }
    return 1;
}
static u128 rho(u128 n) { // a nontrivial factor of an odd composite n (Brent)
    for (u128 c = 1;; c++) {
        u128 y = 2, x = 2, ys = 2, q = 1, g = 1;
#define F_(v) ((mulmod(v, v, n) + c) % n)
        for (u64 r = 1; g == 1; r <<= 1) {
            x = y;
            for (u64 i = 0; i < r; i++) y = F_(y);
            for (u64 k = 0; k < r && g == 1; k += 128) {
                ys = y;
                for (u64 i = 0; i < 128 && i < r - k; i++) y = F_(y), q = mulmod(q, x > y ? x - y : y - x, n);
                g = gcd128(q, n);
            }
        }
        if (g == n)
            do ys = F_(ys), g = gcd128(x > ys ? x - ys : ys - x, n);
            while (g == 1);
#undef F_
        if (g != n) return g;
    }
}
static void factor_rec(u128 n, u128 *pr, int *ex, int *c) {
    if (n == 1) return;
    if (!is_prime128(n)) {
        u128 d = rho(n);
        factor_rec(d, pr, ex, c), factor_rec(n / d, pr, ex, c);
        return;
    }
    for (int i = 0; i < *c; i++)
        if (pr[i] == n) { ex[i]++; return; }
    pr[*c] = n, ex[(*c)++] = 1;
}
static int factor128(u128 n, u128 *pr, int *ex) { // needs build() for the small primes
    int c = 0;
    for (u64 q = 2; q < 1000; q = q == 2 ? 3 : q + 2) {
        if (q > 3 && sp[q >> 1]) continue;
        if (n % q) continue;
        pr[c] = q, ex[c] = 0;
        while (n % q == 0) n /= q, ex[c]++;
        c++;
    }
    factor_rec(n, pr, ex, &c);
    return c;
}
#define DCAP (1 << 17)
static int divisors128(u128 n, u128 *d) {
    u128 pr[64];
    int ex[64], c = factor128(n, pr, ex), nd = 1;
    d[0] = 1;
    for (int i = 0; i < c; i++) {
        int m = nd;
        u128 pw = 1;
        for (int e = 0; e < ex[i]; e++) {
            pw *= pr[i];
            for (int j = 0; j < m; j++) {
                if (nd >= DCAP) { fprintf(stderr, "divisor buffer overflow\n"); exit(3); }
                d[nd++] = d[j] * pw;
            }
        }
    }
    return nd;
}
static _Thread_local u128 dbuf[DCAP];
// Least a <= cap with k | p+a and 4a | p+k, 0 if none.
static u64 a1_big(u64 p, u64 cap) {
    for (u64 a = 1; a <= cap; a++)
        for (int j = 0, nd = divisors128(p + a, dbuf); j < nd; j++)
            if ((p + dbuf[j]) % (4 * a) == 0) return a;
    return 0;
}
// Solutions (h,k,a) of h*k*a = p+k+a with h*k = 1 mod 4, found through the smallest coordinate
// t <= (2p)^(1/3) (ties go to a, then k, then h, so each solution counts once). Returns the count,
// or 1 at the first solution when first is set; the solution goes to w.
static u64 nested_solutions(u64 p, int first, u64 *w) {
    u64 T = (u64)cbrt(2.0 * p), n = 0;
    while ((u128)(T + 1) * (T + 1) * (T + 1) <= 2 * (u128)p) T++;
    while ((u128)T * T * T > 2 * (u128)p) T--;
    for (int role = 0; role < 3; role++)
        for (u64 t = 1; t <= T; t++) {
            u128 m = role == 2 ? (u128)t * p + 1 : (u128)p + t;
            for (int j = 0, nd = divisors128(m, dbuf); j < nd; j++) {
                u128 u = dbuf[j], h, k, a;
                if (role == 0) { // a = t, k = u | p+t, 4t | p+k
                    if ((p + u) % (4 * t)) continue;
                    a = t, k = u;
                    if ((p + k + a) % (k * a)) continue;
                    h = (p + k + a) / (k * a);
                    if (!(t <= k && t <= h)) continue;
                } else if (role == 1) { // k = t, a = u | p+t, q = (p+t)/a = 4g, t | q+1
                    u128 q = m / u;
                    if (q % 4 || (q + 1) % t) continue;
                    k = t, a = u, h = (q + 1) / t;
                    if (!(t < a && t <= h)) continue;
                } else { // h = t: (tk-1)(ta-1) = tp+1 with tk-1 = 0 mod 4
                    u128 v = m / u;
                    if (u % 4 || (u + 1) % t || (v + 1) % t) continue;
                    h = t, k = (u + 1) / t, a = (v + 1) / t;
                    if (!(t < k && t < a)) continue;
                }
                if (h * k * a != (u128)p + k + a || (h * k) % 4 != 1) {
                    fprintf(stderr, "BAD nested solution p=%llu role %d t=%llu\n", p, role, t);
                    exit(3);
                }
                n++;
                if (w) w[0] = (u64)h, w[1] = (u64)k, w[2] = (u64)a;
                if (first) return 1;
            }
        }
    return n;
}

// ---- selftest ----
static int selftest(void) {
    build(200000);
    int bad = 0;
    long primes = 0, total = 0, triples = 0;
    static int mark[10002];
    static u64 kof[10002];
    for (u64 p = 5; p < 20000; p += 4) {
        if (!is_prime(p)) continue;
        primes++;
        u64 G = (p + 1) / 2, ng = 0, na = 0, nc = 0, amin = 0;
        memset(mark, 0, sizeof mark);
        for (u64 g = 1; g <= G; g++) { // g-view
            u64 m = 4 * g, r = m - p % m;
            if (r == m || (m + 1) % r) continue;
            u64 a = (p + r) / m, c = (m + 1) / r * a - 1;
            ng++, mark[g] += 1, kof[g] = r, triples++;
            if (!check(p, g * a, g * a * c, p * g * c) || !check_frac(p, g * a, g * a * c, p * g * c) ||
                check_frac(p, g * a, g * a * c + 1, p * g * c) || check(p, g * a, g * a * c, p * g * c + 1))
                bad++, printf("BAD g-view triple p=%llu g=%llu\n", p, g);
        }
        for (u64 k = 1; k <= 2 * p; k++) // a-view: a <= p, k | p+a <= 2p
            for (u64 a = (k - p % k) % k ? (k - p % k) % k : k; a <= p; a += k) {
                if ((p + k) % (4 * a)) continue;
                u64 g = (p + k) / (4 * a);
                na++, triples++;
                if (!amin || a < amin) amin = a;
                if (g > G || kof[g] != k) bad++, printf("BAD a-view pair p=%llu a=%llu k=%llu\n", p, a, k);
                else mark[g] += 10;
                if (!check_pair(p, a, k)) bad++, printf("BAD a-view triple p=%llu a=%llu k=%llu\n", p, a, k);
            }
        for (u64 k = 1; k <= p + 2; k++) // cubic: (k-1)(a-1) <= p+1, and a | p+1 when k = 1
            for (u64 a = 1, amax = k == 1 ? p + 1 : 1 + (p + 1) / (k - 1); a <= amax; a++) {
                u64 s = p + k + a;
                if (s % (k * a)) continue;
                u64 h = s / (k * a);
                if ((h * k) % 4 != 1) continue;
                u64 g = (h * k - 1) / 4, c = h * a - 1;
                nc++, triples++;
                if (g < 1 || g > G || kof[g] != k) bad++, printf("BAD cubic p=%llu h=%llu k=%llu a=%llu\n", p, h, k, a);
                else mark[g] += 100;
                if (!check(p, g * a, g * a * c, p * g * c)) bad++, printf("BAD cubic triple p=%llu\n", p);
            }
        for (u64 g = 1; g <= G; g++)
            if (mark[g] != 0 && mark[g] != 111) bad++, printf("BAD sets differ p=%llu g=%llu mark=%d\n", p, g, mark[g]);
        if (ng != na || ng != nc) bad++, printf("BAD counts p=%llu g=%llu a=%llu cubic=%llu\n", p, ng, na, nc);
        total += ng;
        u64 a1, b1; // depth() against brute force
        depth(p, (p + 1) / 3, &a1, &b1);
        u64 bb = least_classical_brute(p, (p + 1) / 3);
        if (a1 != amin || b1 != bb) bad++, printf("BAD depth p=%llu a1=%llu/%llu b1=%llu/%llu\n", p, a1, amin, b1, bb);
        if (!!tm_least(p, 4, G) != !!ng)
            bad++, printf("BAD T_4 p=%llu\n", p);
        u64 Gs[4] = {1, (u64)sqrt(p), 4 * (u64)sqrt(p), G};
        for (int i = 0; i < 4; i++)
            if (hits_fast(p, Gs[i]) != ng) bad++, printf("BAD hits_fast p=%llu G=%llu\n", p, Gs[i]);
    }
    // F2: for every n = 1 mod 4 below 3000 (composites too), no nested hit beyond g = (2n+1)/4
    long nc4 = 0;
    for (u64 n = 5; n < 3000; n += 4) {
        u64 last = 0;
        for (u64 g = 1; g <= 4 * n; g++) {
            u64 M = 4 * g;
            for (u64 k = M - n % M; k <= M + 1; k += M)
                if ((M + 1) % k == 0 && (n + k) % M == 0) last = g;
        }
        nc4++;
        if (last > (2 * n + 1) / 4 || !!last != !!tm_least(n, 4, (2 * n + 1) / 4))
            bad++, printf("BAD nested bound n=%llu last g=%llu\n", n, last);
    }
    printf("selftest F2 bound: %ld n = 1 mod 4 below 3000: no hit beyond g=(2n+1)/4\n", nc4);
    printf("selftest (i): %ld primes 1 mod 4 below 20000, %ld hits each way, three views agree pair by pair\n", primes, total);
    printf("selftest (ii): %ld triples checked, %ld outside plain 128-bit cross-multiplication\n", triples, (long)wide);
    // completeness of g <= (2p+1)/m for T_m, against all k = -p mod mg with k <= mg+1, g <= 4p
    long tmc = 0;
    for (u64 m = 4; m <= 10; m++)
        for (u64 p = 2; p < 3000; p++) {
            if (!is_prime(p) || m % p == 0) continue;
            u64 last = 0;
            for (u64 g = 1; g <= 4 * p; g++) {
                u64 M = m * g;
                for (u64 k = M - p % M; k <= M + 1; k += M)
                    if (k && (M + 1) % k == 0 && (p + k) % M == 0) last = g;
            }
            tmc++;
            if (last > (2 * p + 1) / m || !!last != !!tm_least(p, m, (2 * p + 1) / m))
                bad++, printf("BAD T_%llu bound p=%llu last g=%llu\n", m, p, last);
        }
    printf("selftest T_m bound: %ld (m,p) with 4<=m<=10, p<3000: no hit beyond g=(2p+1)/m\n", tmc);
    // (iii) classical family
    u64 tests[4] = {409, 577, 5, 13}, want[4] = {0, 0, 1, 1};
    for (int i = 0; i < 4; i++) {
        u64 p = tests[i], b = least_classical_brute(p, (p + 1) / 3);
        if (!!b != want[i]) bad++;
        if (b) {
            u64 d = witness_b(p, b);
            if (!check_classical(p, b, d)) bad++;
            printf("selftest (iii): p=%llu classical b=%llu d=%llu A=%llu c=%llu, checked\n", p, b, d,
                   (d + 1) / (4 * b), (p + b) / d);
        } else
            printf("selftest (iii): p=%llu no classical pair with b <= %llu\n", p, (p + 1) / 3);
    }
    // F4: Miller-Rabin, rho factoring, the three-role enumeration and a1_big
    for (u64 n = 0; n < 200000; n++)
        if (is_prime128(n) != (n < 2 ? 0 : is_prime(n))) bad++, printf("BAD is_prime128 %llu\n", n);
    for (u64 i = 1; i <= 300; i++) {
        u128 n = (u128)(4000000000000000ULL + 7919 * i) * (200000 - 37 * i) + 1, pr[64], prod = 1;
        int ex[64], c = factor128(n, pr, ex);
        for (int j = 0; j < c; j++) {
            if (!is_prime128(pr[j])) bad++;
            for (int e = 0; e < ex[j]; e++) prod *= pr[j];
        }
        if (prod != n) bad++, printf("BAD factor128 i=%llu\n", i);
    }
    long f4 = 0;
    for (u64 p = 5; p < 20000; p += 4) {
        if (!is_prime(p)) continue;
        u64 a1, b1, n3 = nested_solutions(p, 0, 0);
        depth(p, 1, &a1, &b1);
        if (n3 != hits(p) || a1_big(p, 20000) != a1 || !!nested_solutions(p, 1, 0) != !!n3)
            bad++, printf("BAD three roles p=%llu: %llu vs N=%llu\n", p, n3, hits(p));
        f4++;
    }
    u64 n5 = nested_solutions(5101441, 0, 0), n12 = nested_solutions(12289, 0, 0);
    if (n5 != 1 || n12 != 2) bad++;
    printf("selftest F4: rho factoring of 300 numbers near 8e20 multiplies back; three-role count = N(p) for %ld primes; "
           "N(5101441)=%llu, N(12289)=%llu\n", f4, n5, n12);
    printf(bad ? "SELFTEST FAILED: %d\n" : "selftest passed\n", bad);
    return bad != 0;
}

// ---- Q1: depth ----
static uint32_t *A1;
static uint16_t *B1;
static void depth_chunk(u64 lo, u64 hi) {
    for (u64 p = lo + ((5 - lo % 4) % 4); p < hi; p += 4) {
        if (p < 5 || !is_prime(p)) continue;
        u64 a, b;
        depth(p, BCAP, &a, &b);
        A1[p / 4] = a, B1[p / 4] = b;
    }
}
static void print_hist(const char *name, long *h, long over, long capped) {
    printf("%s histogram:", name);
    for (int i = 1; i <= 12; i++) printf(" %d:%ld", i, h[i]);
    printf(" >12:%ld", over);
    if (capped >= 0) printf(" none<=%d:%ld", BCAP, capped);
    printf("\n");
}
static int cmd_depth(u64 N) {
    build(N + BCAP + 2);
    A1 = calloc(N / 4 + 1, 4), B1 = calloc(N / 4 + 1, 2);
    parallel(0, N + 1, 1 << 16, depth_chunk);
    long ha[13] = {0}, hb[13] = {0}, oa = 0, ob = 0, cap = 0, fails = 0, cnt = 0, bad = 0;
    u64 besta = 0, bestb = 0, top[10][2] = {{0}}; // ten largest a1: (a1, p)
    double sa = 0;
    for (u64 p = 5; p <= N; p += 4) {
        if (!is_prime(p)) continue;
        cnt++;
        u64 a = A1[p / 4], b = B1[p / 4];
        if (a > top[9][0]) {
            int i = 9;
            for (; i > 0 && top[i - 1][0] < a; i--) top[i][0] = top[i - 1][0], top[i][1] = top[i - 1][1];
            top[i][0] = a, top[i][1] = p;
        }
        if (!a) fails++, printf("FAIL nested p=%llu\n", p);
        if (a <= 12) ha[a]++; else oa++;
        sa += a;
        if (a > besta) {
            besta = a;
            u64 k = witness_a(p, a), g = (p + k) / (4 * a);
            int ok = check_pair(p, a, k);
            bad += !ok;
            printf("a1 record: p=%llu a1=%llu k=%llu g=%llu c=%llu %s\n", p, a, k, g, (p + a) / k, ok ? "checked" : "BAD");
        }
        if (!b) {
            // ponytail: full search past the cap, fine while capped primes are few
            if (++cap <= 40)
                printf("b1 cap: p=%llu has no classical pair with b <= %d; least b <= (p+1)/3: %llu\n", p, BCAP,
                       least_classical_brute(p, (p + 1) / 3));
            continue;
        }
        if (b <= 12) hb[b]++; else ob++;
        if (b > bestb) {
            bestb = b;
            u64 d = witness_b(p, b);
            int ok = check_classical(p, b, d);
            bad += !ok;
            printf("b1 record: p=%llu b1=%llu d=%llu %s\n", p, b, d, ok ? "checked" : "BAD");
        }
    }
    printf("primes 1 mod 4 up to %llu: %ld, nested failures %ld, max a1 %llu, mean a1 %.4f\n", N, cnt, fails, besta, sa / cnt);
    print_hist("a1", ha, oa, -1);
    print_hist("b1", hb, ob, cap);
    printf("max b1 below cap %llu, primes reaching cap %ld, bad checks %ld\n", bestb, cap, bad);
    printf("ten largest a1:");
    for (int i = 0; i < 10; i++) printf(" p=%llu(a1=%llu)", top[i][1], top[i][0]);
    printf("\n");
    return fails || bad;
}

// ---- Q2: count ----
static uint32_t *NH;
static void count_chunk(u64 lo, u64 hi) {
    for (u64 p = lo + ((5 - lo % 4) % 4); p < hi; p += 4)
        if (p >= 5 && is_prime(p)) NH[p / 4] = hits(p);
}
static int special(u64 p) {
    u64 r = p % 840;
    return r == 1 || r == 121 || r == 169 || r == 289 || r == 361 || r == 529;
}
static int cmd_count(u64 N, int argc, char **argv) {
    build(N);
    NH = calloc(N / 4 + 1, 4);
    parallel(0, N, 1 << 13, count_chunk);
    for (int sel = 0; sel < 2; sel++) {
        printf(sel ? "\np mod 840 in {1,121,169,289,361,529}:\n" : "all primes 1 mod 4 below %llu:\n", N);
        printf("%-22s %8s %14s %8s %10s\n", "range", "primes", "mean N/ln^2p", "min N", "at p");
        for (int j = 2; (1ULL << j) < N; j++) {
            u64 lo = 1ULL << j, hi = 2 * lo, mn = UINT64_MAX, at = 0;
            long c = 0;
            double s = 0;
            for (u64 p = lo + ((5 - lo % 4) % 4); p < hi && p < N; p += 4) {
                if (p < 5 || !is_prime(p) || (sel && !special(p))) continue;
                u64 n = NH[p / 4];
                c++, s += n / (log(p) * log(p));
                if (n < mn) mn = n, at = p;
            }
            if (c) printf("[2^%-2d, 2^%-2d)%12s %8ld %14.4f %8llu %10llu\n", j, j + 1, "", c, s / c, mn, at);
        }
    }
    printf("\nprimes with N(p) <= 2:");
    for (u64 p = 5; p < N; p += 4)
        if (is_prime(p) && NH[p / 4] <= 2) printf(" %llu(%u)", p, NH[p / 4]);
    printf("\n");
    for (int i = 0; i < argc; i++) {
        u64 p = strtoull(argv[i], 0, 10);
        printf("N(%llu) = %llu  (p mod 4 = %llu)\n", p, hits(p), p % 4);
    }
    return 0;
}

// ---- Q3: numerators ----
static uint8_t *F;
static u64 M_;
static void numer_chunk(u64 lo, u64 hi) {
    for (u64 p = lo; p < hi; p++)
        if (is_prime(p) && M_ % p) F[p] = !tm_least(p, M_, (2 * p + 1) / M_);
}
static int cmd_numer(u64 N) {
    build(N);
    F = calloc(N, 1);
    for (M_ = 5; M_ <= 10; M_++) {
        memset(F, 0, N);
        parallel(0, N, 1 << 12, numer_chunk);
        long c = 0, big = 0, dec[12] = {0}, res[11] = {0};
        printf("m=%llu failures:", M_);
        for (u64 p = 2; p < N; p++)
            if (F[p]) {
                printf(" %llu", p), c++, res[p % M_]++, big += p >= 2521;
                int j = 0;
                for (u64 t = p; t >= 10; t /= 10) j++;
                dec[j]++;
            }
        printf("\nm=%llu: %ld primes below %llu fail T_%llu; by decade:", M_, c, N, M_);
        for (int j = 0; j < 12; j++)
            if (dec[j]) printf(" [1e%d,1e%d):%ld", j, j + 1, dec[j]);
        printf("; by p mod %llu:", M_);
        for (u64 r = 0; r < M_; r++)
            if (res[r]) printf(" %llu:%ld", r, res[r]);
        printf("\n");
        // Whole residue classes? Least Q <= 2520 such that above 2520 no passing prime shares a
        // class mod Q with a failure.
        u64 Q = 2;
        for (; Q <= 2520 && big; Q++) {
            char *st = calloc(Q, 1);
            int ok = 1;
            for (u64 p = 2521; p < N; p++)
                if (F[p]) st[p % Q] = 1;
            for (u64 p = 2521; p < N && ok; p++)
                if (is_prime(p) && M_ % p && !F[p] && st[p % Q]) ok = 0;
            free(st);
            if (ok) break;
        }
        if (big) printf(Q <= 2520 ? "m=%llu: above 2520 failures fill whole classes mod %llu\n"
                                : "m=%llu: failures are not whole residue classes for any modulus <= %llu\n",
                      M_, Q <= 2520 ? Q : 2520);
    }
    return 0;
}

// ---- Q4: least g ----
static uint32_t *LG;
static void least_chunk(u64 lo, u64 hi) {
    for (u64 p = lo + ((5 - lo % 4) % 4); p < hi; p += 4)
        if (p >= 5 && is_prime(p)) LG[p / 4] = tm_least(p, 4, (p + 1) / 2);
}
static int cmd_least(u64 N) {
    build(N);
    LG = calloc(N / 4 + 1, 4);
    parallel(0, N + 1, 1 << 16, least_chunk);
    u64 best = 0;
    long cnt = 0, fails = 0;
    double s = 0;
    for (u64 p = 5; p <= N; p += 4) {
        if (!is_prime(p)) continue;
        u64 g = LG[p / 4];
        cnt++, s += g;
        if (!g) fails++, printf("FAIL %llu\n", p);
        else if (g > best) best = g, printf("record: p=%llu least g=%llu r=%llu\n", p, g, 4 * g - p % (4 * g));
    }
    printf("primes 1 mod 4 up to %llu: %ld, failures %ld, mean least g %.2f\n", N, cnt, fails, s / cnt);
    return fails != 0;
}

static void print_factored(u64 n) {
    u64 pr[20];
    int ex[20], c = factor(n, pr, ex);
    for (int i = 0; i < c; i++) {
        printf("%s%llu", i ? "*" : "", pr[i]);
        if (ex[i] > 1) printf("^%d", ex[i]);
    }
}

// ---- F1: N(p) for p mod 840 in {1,121,169,289,361,529} ----
static u64 *PL;
static uint32_t *NC;
static _Atomic long mism;
static void census_chunk(u64 lo, u64 hi) {
    for (u64 i = lo; i < hi; i++) {
        u64 p = PL[i];
        NC[i] = hits_fast(p, 4 * (u64)sqrt(p));
        if (p < 2000000 && NC[i] != hits(p)) mism++; // cross-check against the direct count
    }
}
static int cmd_census(u64 N, int argc, char **argv) {
    build(N + (u64)sqrt(N) + 10); // hits_fast needs p+a with a <= sqrt(p)/16 + 2
    u64 np = 0, cap = N / 400 + 100;
    PL = malloc(cap * 8);
    for (u64 p = 5; p < N; p += 4)
        if (special(p) && is_prime(p)) PL[np++] = p;
    NC = calloc(np, 4);
    parallel(0, np, 64, census_chunk);
    printf("primes 1 mod 4 below %llu with p mod 840 in {1,121,169,289,361,529}: %llu; mismatches with the direct count below 2e6: %ld\n",
           N, np, (long)mism);
    printf("%-14s %7s %6s %6s %6s %6s %6s %13s\n", "decade", "primes", "N=1", "N=2", "N=3", "N=4", "N=5", "mean N/ln^2p");
    for (u64 lo = 1, j = 0; lo < N; lo *= 10, j++) {
        long c = 0, h[6] = {0};
        double s = 0;
        for (u64 i = 0; i < np; i++)
            if (PL[i] >= lo && PL[i] < 10 * lo) {
                c++, s += NC[i] / (log(PL[i]) * log(PL[i]));
                if (NC[i] <= 5) h[NC[i]]++;
            }
        if (c) printf("[1e%llu,1e%llu)%*s %7ld %6ld %6ld %6ld %6ld %6ld %13.4f\n", j, j + 1, j < 9 ? 6 : 4, "", c, h[1], h[2], h[3], h[4], h[5], s / c);
    }
    printf("N(p) <= 2:\n");
    for (u64 i = 0; i < np; i++)
        if (NC[i] <= 2) {
            printf("  p=%llu N=%u p-1=", PL[i], NC[i]);
            print_factored(PL[i] - 1);
            printf("\n");
        }
    for (int i = 0; i < argc; i++) {
        u64 p = strtoull(argv[i], 0, 10);
        printf("N(%llu) = %llu  (p mod 840 = %llu)\n", p, hits(p), p % 840);
    }
    return mism != 0;
}

// ---- F2: odd n = 1 mod 4, not squares, failing the nested test ----
static void comp_chunk(u64 lo, u64 hi) {
    for (u64 n = lo + ((5 - lo % 4) % 4); n < hi; n += 4) {
        u64 r = (u64)sqrt((double)n);
        while (r * r > n) r--;
        while ((r + 1) * (r + 1) <= n) r++;
        if (n > 1 && r * r != n) F[n] = !tm_least(n, 4, (2 * n + 1) / 4);
    }
}
static int cmd_composite(u64 N) {
    build(N);
    F = calloc(N, 1);
    parallel(0, N, 1 << 14, comp_chunk);
    long c = 0, dec[12] = {0}, om[12] = {0}, bigom[16] = {0}, sqf = 0, q3[12] = {0}, primes = 0, m24[24] = {0};
    for (u64 n = 5; n < N; n += 4) {
        if (!F[n]) continue;
        u64 pr[20];
        int ex[20], k = factor(n, pr, ex), O = 0, t3 = 0, sf = 1;
        for (int i = 0; i < k; i++) O += ex[i], t3 += pr[i] % 4 == 3, sf &= ex[i] == 1;
        int j = 0;
        for (u64 t = n; t >= 10; t /= 10) j++;
        c++, dec[j]++, om[k]++, bigom[O]++, sqf += sf, q3[t3]++, primes += k == 1 && O == 1, m24[n % 24]++;
        if (c <= 300) {
            printf("fail n=%llu = ", n);
            print_factored(n);
            printf("\n");
        }
    }
    printf("non-square n = 1 mod 4, 1 < n < %llu, failing: %ld (primes among them: %ld, squarefree: %ld)\n", N, c, primes, sqf);
    printf("by decade:");
    for (int j = 0; j < 12; j++) if (dec[j]) printf(" [1e%d,1e%d):%ld", j, j + 1, dec[j]);
    printf("\ndistinct prime factors:");
    for (int j = 0; j < 12; j++) if (om[j]) printf(" %d:%ld", j, om[j]);
    printf("\nprime factors with multiplicity:");
    for (int j = 0; j < 16; j++) if (bigom[j]) printf(" %d:%ld", j, bigom[j]);
    printf("\ndistinct prime factors = 3 mod 4:");
    for (int j = 0; j < 12; j++) if (q3[j]) printf(" %d:%ld", j, q3[j]);
    printf("\nn mod 24:");
    for (int j = 0; j < 24; j++) if (m24[j]) printf(" %d:%ld", j, m24[j]);
    printf("\n");
    return 0;
}

// ---- F3: triples H*b*c = p+b+c with H = 3 mod 4 ----
static int cmd_parity(u64 N) {
    build(N + 10);
    enum { K = 5 };
    const char *name[K] = {"|A| mod 4", "|A_bad| mod 4", "|A_good|/2 mod 2", "N(p) mod 2", "N(p) mod 4"};
    static u64 ps[100000], val[100000][K];
    long np = 0, even = 0, weird = 0, tab[16][4][2] = {{{0}}};
    for (u64 p = 5; p < N; p += 4) {
        if (!is_prime(p)) continue;
        u64 tot = 0, bad = 0, good = 0, n = hits(p);
        for (u64 b = 1; b <= p + 2; b++) // (b-1)(c-1) <= p+1, and c | p+1 when b = 1
            for (u64 c = 1, cmax = b == 1 ? p + 1 : 1 + (p + 1) / (b - 1); c <= cmax; c++) {
                u64 s = p + b + c;
                if (s % (b * c) || (s / (b * c)) % 4 != 3) continue;
                tot++;
                if (b % 4 == 3 || c % 4 == 3) good++;
                else bad++, weird += b % 4 != 1 || c % 4 != 1;
            }
        even += tot % 2 == 0 || good % 2;
        tab[p % 16][bad % 4][(good / 2) % 2]++;
        ps[np] = p;
        u64 v[K] = {tot % 4, bad % 4, (good / 2) % 2, n % 2, n % 4};
        memcpy(val[np++], v, sizeof v);
    }
    printf("primes 1 mod 4 below %llu: %ld; |A| even or |A_good| odd: %ld; bad triples not b=c=1 mod 4: %ld\n", N, np, even, weird);
    printf("p mod 16: counts of (|A_bad| mod 4, |A_good|/2 mod 2)\n");
    for (int r = 1; r < 16; r += 4)
        printf("  %2d: (1,0):%ld (1,1):%ld (3,0):%ld (3,1):%ld   others:%ld\n", r, tab[r][1][0], tab[r][1][1], tab[r][3][0],
               tab[r][3][1], tab[r][0][0] + tab[r][0][1] + tab[r][2][0] + tab[r][2][1]);
    for (int k = 0; k < K; k++) { // least modulus Q with the value a function of p mod Q
        u64 Q = 1;
        for (; Q <= 2000; Q++) {
            static int8_t seen[2001];
            memset(seen, -1, sizeof seen);
            int ok = 1;
            for (long i = 0; i < np && ok; i++) {
                int8_t *s = &seen[ps[i] % Q];
                if (*s < 0) *s = (int8_t)val[i][k];
                else ok = *s == (int8_t)val[i][k];
            }
            if (ok) break;
        }
        long ones = 0;
        for (long i = 0; i < np; i++) ones += val[i][k] != val[0][k];
        if (Q <= 2000) printf("%-17s determined by p mod %llu (%.1f primes per residue class 1 mod 4)\n", name[k], Q, np / (Q / 4.0));
        else printf("%-17s not a function of p mod Q for any Q <= 2000; differs from its value at p=5 for %ld of %ld\n", name[k], ones, np);
    }
    for (int a = 0; a < 3; a++) { // |A| and |A_bad| are odd: compare whether they are 3 mod 4
        long agree = 0;
        for (long i = 0; i < np; i++) agree += (a < 2 ? val[i][a] == 3 : val[i][a]) == val[i][3];
        printf("%s %s equals N(p) mod 2 for %ld of %ld\n", name[a], a < 2 ? "= 3" : "", agree, np);
    }
    return even != 0;
}

// ---- F4: directed search for a failure among p = 1 + L*t, L smooth ----
#define A1CAP 20000
static int fam;
static u64 Ls[128], nL, TPER = 300000, PMAX, SCALE = 1;
static _Atomic long fprimes;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static u64 fbest, fbestp, top10[10][3], sus[4096][5], nsus; // top10: a1, p, family; sus: p, solved, h, k, a
static void smooth_one(u64 p) {
    if (!is_prime128(p)) return;
    fprimes++;
    u64 a = a1_big(p, A1CAP), w[3] = {0}, solved = 1;
    if (!a) solved = nested_solutions(p, 1, w);
    pthread_mutex_lock(&mu);
    if (!a) {
        if (nsus < 4096) sus[nsus][0] = p, sus[nsus][1] = solved, memcpy(&sus[nsus][2], w, sizeof w);
        nsus++;
    } else {
        if (a > fbest || (a == fbest && p < fbestp)) fbest = a, fbestp = p;
        int dup = 0;
        for (int i = 0; i < 10; i++) dup |= top10[i][1] == p;
        if (!dup && a > top10[9][0]) {
            int i = 9;
            for (; i > 0 && top10[i - 1][0] < a; i--) memcpy(top10[i], top10[i - 1], sizeof top10[i]);
            top10[i][0] = a, top10[i][1] = p, top10[i][2] = fam;
        }
    }
    pthread_mutex_unlock(&mu);
}
static void smooth_chunk(u64 lo, u64 hi) {
    for (u64 i = lo; i < hi; i++) {
        if (fam == 'A') { // p = t*2^s + 1, 20 <= s <= 50, odd t < 20000*SCALE, p <= 4e15
            u64 s = 20 + i / (10000 * SCALE), t = 2 * (i % (10000 * SCALE)) + 1;
            if (t <= (4000000000000000ULL - 1) >> s) smooth_one((t << s) + 1);
        } else if (fam == 'B') { // p = L*t + 1 <= 1e13, t <= TPER*SCALE
            u64 L = Ls[i / (TPER * SCALE)], t = i % (TPER * SCALE) + 1;
            if (t <= (PMAX - 1) / L) smooth_one(L * t + 1);
        } else // p = 55440*i + 1 <= 2e11*SCALE
            smooth_one(55440 * i + 1);
    }
}
static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
static int cmd_smooth(const char *which, u64 scale) {
    SCALE = scale ? scale : 1;
    build(1000000);
    for (u64 j = 0; j <= 20; j++) Ls[nL++] = 2520ULL << j;
    for (u64 j = 0; j <= 16; j++) Ls[nL++] = 27720ULL << j;
    for (u64 j = 0; j <= 12; j++) Ls[nL++] = 360360ULL << j;
    for (u64 i = 1, m = 3; i <= 3; i++, m *= 3)
        for (u64 j = 0; j <= 8; j++) Ls[nL++] = (720720ULL * m) << j;
    PMAX = 10000000000000ULL;
    long totsus = 0;
    for (const char *f = which; *f; f++) {
        fam = *f, fprimes = 0, fbest = fbestp = 0;
        u64 n0 = nsus, hi = fam == 'A' ? 31 * 10000 * SCALE : fam == 'B' ? nL * TPER * SCALE : 200000000000ULL * SCALE / 55440 + 1;
        double t0 = now();
        parallel(fam == 'C' ? 1 : 0, hi, 256, smooth_chunk);
        printf("family %c: %ld primes, largest a1 %llu at p=%llu, suspects (no a <= %d) %llu, %.1f s\n", fam,
               (long)fprimes, fbest, fbestp, A1CAP, nsus - n0, now() - t0);
        fflush(stdout);
    }
    printf("ten largest a1 overall:\n");
    for (int i = 0; i < 10 && top10[i][0]; i++) {
        u128 pr[64];
        int ex[64], c = factor128(top10[i][1] - 1, pr, ex);
        printf("  a1=%llu p=%llu (family %c) p-1=", top10[i][0], top10[i][1], (int)top10[i][2]);
        for (int j = 0; j < c; j++) printf("%s%llu%s", j ? "*" : "", (u64)pr[j], ex[j] > 1 ? "^" : ""), ex[j] > 1 ? printf("%d", ex[j]) : 0;
        printf("\n");
    }
    for (u64 i = 0; i < nsus && i < 4096; i++) {
        totsus += !sus[i][1];
        if (sus[i][1]) printf("suspect p=%llu: solved by (h,k,a)=(%llu,%llu,%llu)\n", sus[i][0], sus[i][2], sus[i][3], sus[i][4]);
        else printf("suspect p=%llu: NO nested solution (complete three-role enumeration)\n", sus[i][0]);
    }
    printf("suspects %llu, proved failures %ld\n", nsus, totsus);
    return totsus != 0;
}

int main(int argc, char **argv) {
    const char *c = argc > 1 ? argv[1] : "";
    u64 N = argc > 2 ? (u64)strtod(argv[2], 0) : 0;
    if (!strcmp(c, "selftest")) return selftest();
    if (!strcmp(c, "smooth")) return cmd_smooth(argc > 2 ? argv[2] : "ABC", argc > 3 ? strtoull(argv[3], 0, 10) : 1);
    if (!strcmp(c, "depth") && N) return cmd_depth(N);
    if (!strcmp(c, "count") && N) return cmd_count(N, argc - 3, argv + 3);
    if (!strcmp(c, "numer") && N) return cmd_numer(N);
    if (!strcmp(c, "least") && N) return cmd_least(N);
    if (!strcmp(c, "census") && N) return cmd_census(N, argc - 3, argv + 3);
    if (!strcmp(c, "composite") && N) return cmd_composite(N);
    if (!strcmp(c, "parity") && N) return cmd_parity(N);
    fprintf(stderr, "usage: %s selftest | depth N | count N [p ...] | numer N | least N\n"
                    "       | census N [p ...] | composite N | parity N | smooth [ABC]\n", argv[0]);
    return 2;
}
