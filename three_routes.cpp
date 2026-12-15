// Exact first combined round of the three routes (x, m, last z) for primes
// p = 1,121,169,289,361,529 mod 840. Round j succeeds if ANY of the tests succeeds:
//   X(j): a=4j-1, x=(p+a)/4.  Some divisor d of x^2 with d = -x or d = -1/4 (mod a).
//         (Same as: a divisor of (px)^2 congruent to -px mod a, since p = 4x mod a.)
//   M(j): n=4jp+1. Some divisor f of n with f = -1 (mod 4s), s = least s with j | s^2.
//         (Same as: f = 4Y-1 with j | Y^2.)
//   Z(j): v=4j-1, Z=(pv+1)/4. Some divisor d of Z^2 with d = -Z (mod v).
// These are the tests of stress_windows.cpp, with full factorization (trial division
// below 2048, then deterministic Miller-Rabin and Pollard rho) so that p up to 1e11 works.
//
// Build:  clang++ -O3 -std=c++17 -o three_routes three_routes.cpp
// Usage:  ./three_routes LO HI [THREADS=5] [EXACT_UPTO=HI]
//   Scans primes p in (LO,HI], HI <= 1e11. Histogram per decade (10^(d-1),10^d].
//   For p > EXACT_UPTO a prime is counted only as "<=8" as soon as some test in rounds
//   1..8 succeeds using small prime factors alone; all others get the exact first round.
//   So first-hit >= 9 is always exact and complete. Rounds are searched up to RMAX=64.
//   ./three_routes selftest   checks the five example rows and brute-force divisor tests.
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>
using u64 = unsigned long long;
typedef __uint128_t u128;
static const int RMAX = 64, TB = 2048; // residues live mod <= 4*RMAX = 256
static std::vector<unsigned> pr;       // primes below 320000
static int nsmall;                     // how many are below TB

struct Mont { // odd n < 2^63
    u64 n, ni, one, r2;
    explicit Mont(u64 m) : n(m) {
        u64 inv = n;
        for (int i = 0; i < 5; i++)
            inv *= 2 - n * inv;
        ni = -inv;
        one = (-n) % n;
        r2 = (u128)one * one % n;
    }
    u64 mul(u64 a, u64 b) const {
        u128 t = (u128)a * b;
        u64 u = (t + (u128)((u64)t * ni) * n) >> 64;
        return u >= n ? u - n : u;
    }
};
static bool isprime(u64 n) { // odd n > 37 without small factors, n < 3.4e14 (7 bases suffice)
    Mont M(n);
    u64 d = n - 1;
    int s = 0;
    while (!(d & 1)) {
        d >>= 1;
        s++;
    }
    for (u64 b : {2, 3, 5, 7, 11, 13, 17}) {
        u64 a = M.mul(b, M.r2), x = M.one;
        for (u64 e = d; e; e >>= 1) {
            if (e & 1)
                x = M.mul(x, a);
            a = M.mul(a, a);
        }
        if (x == M.one || x == n - M.one)
            continue;
        bool ok = false;
        for (int i = 1; i < s && !ok; i++) {
            x = M.mul(x, x);
            ok = x == n - M.one;
        }
        if (!ok)
            return false;
    }
    return true;
}
static u64 gcd(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}
static u64 rho(u64 n) { // odd composite, not a prime power; returns a proper factor
    Mont M(n);
    for (u64 c = 1;; c++) {
        auto f = [&](u64 x) {
            u64 y = M.mul(x, x) + c;
            return y >= n ? y - n : y;
        };
        u64 x = 2, y = 2, g = 1, xs, ys;
        while (g == 1) {
            xs = x;
            ys = y;
            u64 q = M.one;
            for (int i = 0; i < 64; i++) {
                x = f(x);
                y = f(f(y));
                q = M.mul(q, x > y ? x - y : y - x);
            }
            g = gcd(q, n);
        }
        if (g == n) { // overshoot inside the batch, redo it one step at a time
            x = xs;
            y = ys;
            g = 1;
            while (g == 1) {
                x = f(x);
                y = f(f(y));
                g = gcd(x > y ? x - y : y - x, n);
            }
        }
        if (g < n)
            return g;
    }
}
static void split(u64 c, std::vector<u64> &out) { // prime factors of c, all above TB
    if (c == 1)
        return;
    if (c < (u64)TB * TB || isprime(c)) {
        out.push_back(c);
        return;
    }
    u64 r = (u64)llround(sqrt((double)c)), t = (u64)llround(cbrt((double)c));
    if (r * r == c) {
        split(r, out);
        split(r, out);
        return;
    }
    if (t * t * t == c) {
        out.insert(out.end(), 3, t);
        return;
    }
    u64 d = rho(c);
    split(d, out);
    split(c / d, out);
}

// Divisor residues of n (or n^2 if sq) mod `mod`. Returns 1 if t1 or t2 is attained,
// 0 if not, 2 if undecided because full==false and a large cofactor was left unfactored.
static int test(u64 n, int mod, int t1, int t2, bool sq, bool full) {
    unsigned char S[256], cur[256], nx[256];
    memset(S, 0, mod);
    S[1 % mod] = 1;
    auto extend = [&](u64 q, int e) {
        int r = q % mod;
        memcpy(cur, S, mod);
        for (int k = sq ? 2 * e : e; k--;) {
            memset(nx, 0, mod);
            for (int i = 0; i < mod; i++)
                if (cur[i])
                    nx[i * r % mod] = 1;
            memcpy(cur, nx, mod);
            for (int i = 0; i < mod; i++)
                S[i] |= cur[i];
        }
        return S[t1] || S[t2];
    };
    if (S[t1] || S[t2])
        return 1;
    u64 c = n;
    for (int i = 0; i < nsmall; i++) {
        u64 q = pr[i];
        if (q * q > c)
            break;
        if (c % q)
            continue;
        int e = 0;
        do {
            c /= q;
            e++;
        } while (c % q == 0);
        if (extend(q, e))
            return 1;
    }
    if (c == 1)
        return 0;
    if (c < (u64)TB * TB)
        return extend(c, 1);
    if (!full)
        return 2;
    std::vector<u64> fs;
    split(c, fs);
    for (u64 q : fs)
        if (extend(q, 1))
            return 1; // repeated q extends once per copy
    return 0;
}
static int sOf(int m) { // least s with m | s^2
    int s = 1;
    for (int q = 2; q <= m; q++) {
        int e = 0;
        while (m % q == 0) {
            m /= q;
            e++;
        }
        for (int k = 0; k < (e + 1) / 2; k++)
            s *= q;
    }
    return s;
}
static int route(u64 p, int j, int which, bool full) { // 0 x, 1 m, 2 z
    int a = 4 * j - 1;
    if (which == 0) {
        u64 x = (p + a) / 4;
        return test(x, a, (a - (int)(x % a)) % a, a - j, true, full);
    }
    if (which == 1) {
        int mod = 4 * sOf(j);
        return test(4 * (u64)j * p + 1, mod, mod - 1, mod - 1, false, full);
    }
    u64 Z = (p * a + 1) / 4;
    int t = (a - (int)(Z % a)) % a;
    return test(Z, a, t, t, true, full);
}
static int firstRoute(u64 p, int which) {
    for (int j = 1; j <= RMAX; j++)
        if (route(p, j, which, true) == 1)
            return j;
    return RMAX + 1;
}
// Exact first combined round (RMAX+1 if none), or 0 meaning "<=8, not resolved" when lump.
static int firstHit(u64 p, bool lump) {
    if (lump)
        for (int j = 1; j <= 8; j++)
            for (int w = 0; w < 3; w++)
                if (route(p, j, w, false) == 1)
                    return 0;
    for (int j = 1; j <= RMAX; j++) {
        int st[3];
        for (int w = 0; w < 3; w++)
            if ((st[w] = route(p, j, w, false)) == 1)
                return j;
        for (int w = 0; w < 3; w++)
            if (st[w] == 2 && route(p, j, w, true) == 1)
                return j;
    }
    return RMAX + 1;
}

static const int R6[6] = {1, 121, 169, 289, 361, 529};
struct Stats {
    u64 h[13][RMAX + 2] = {}, first[13][RMAX + 2] = {};
    std::vector<std::pair<u64, int>> big;
    void add(u64 p, int j) {
        int d = 6;
        for (u64 t = 1000000; p > t; t *= 10)
            d++;
        if (!h[d][j]++ || p < first[d][j])
            first[d][j] = p;
        if (j >= 9)
            big.push_back({p, j});
    }
};

static int selftest() {
    // Brute force over all divisors, for small p, against the residue propagation.
    for (u64 p = 5; p < 600; p += 4)
        for (int j = 1; j <= 40; j++) {
            int a = 4 * j - 1, mod = 4 * sOf(j);
            u64 x = (p + a) / 4, n = 4 * j * p + 1, Z = (p * a + 1) / 4;
            bool bx = false, bm = false, bz = false;
            for (u64 d = 1; d <= x; d++)
                if (x * x % d == 0)
                    bx |= (d + x) % a == 0 || (4 * d + 1) % a == 0 || (x * x / d + x) % a == 0 ||
                          (4 * (x * x / d) + 1) % a == 0;
            for (u64 f = 1; f <= n; f++)
                if (n % f == 0)
                    bm |= (f + 1) % mod == 0 && ((f + 1) / 4) * ((f + 1) / 4) % j == 0;
            if (Z < 3000000) {
                for (u64 d = 1; d <= Z; d++)
                    if ((u128)Z * Z % d == 0)
                        bz |= (d + Z) % a == 0 || (u64)(((u128)Z * Z / d + Z) % a) == 0;
            } else
                bz = route(p, j, 2, true);
            if (bx != (route(p, j, 0, true) == 1) || bm != (route(p, j, 1, true) == 1) ||
                bz != (route(p, j, 2, true) == 1)) {
                printf("MISMATCH p=%llu j=%d\n", p, j);
                return 1;
            }
        }
    // Factorization path: rebuild n from its factors.
    for (u64 n = 99999999977ULL; n < 100000020001ULL; n += 2) {
        u64 c = n;
        for (int i = 0; i < nsmall; i++)
            while (c % pr[i] == 0)
                c /= pr[i];
        std::vector<u64> fs;
        split(c, fs);
        u64 prod = 1;
        for (u64 q : fs) {
            prod *= q;
            for (int i = 0; i < (int)pr.size() && (u64)pr[i] * pr[i] <= q; i++)
                if (q % pr[i] == 0) {
                    printf("NONPRIME %llu\n", q);
                    return 1;
                }
        }
        if (prod != c) {
            printf("BADFACTOR %llu\n", n);
            return 1;
        }
    }
    const u64 P[5] = {1129, 8803369, 30795601, 106376209, 1411628761};
    const int E[5][3] = {
        {3, 5, 1}, {27, 4, 4}, {8, 11, 8}, {18, 34, 3}, {12, 10, 9}}; // README / test_windows.py
    for (int i = 0; i < 5; i++)
        for (int w = 0; w < 3; w++)
            if (firstRoute(P[i], w) != E[i][w]) {
                printf("README MISMATCH p=%llu route %d got %d\n", P[i], w, firstRoute(P[i], w));
                return 1;
            }
    puts("selftest ok");
    return 0;
}

int main(int argc, char **argv) {
    {
        std::vector<char> sv(320001);
        for (u64 i = 2; i <= 320000; i++)
            if (!sv[i]) {
                pr.push_back(i);
                for (u64 k = i * i; k <= 320000; k += i)
                    sv[k] = 1;
            }
    }
    while (pr[nsmall] < TB)
        nsmall++;
    if (argc == 2 && !strcmp(argv[1], "selftest"))
        return selftest();
    if (argc < 3) {
        fprintf(stderr, "usage: %s LO HI [THREADS=5] [EXACT_UPTO=HI] | selftest\n", argv[0]);
        return 2;
    }
    u64 lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
    int nt = argc > 3 ? atoi(argv[3]) : 5;
    u64 exact = argc > 4 ? strtoull(argv[4], 0, 10) : hi;
    if (hi <= lo || hi > 100000000000ULL || nt < 1)
        return 2;
    int nsp = 0;
    while (nsp < (int)pr.size() && (u64)pr[nsp] * pr[nsp] <= hi)
        nsp++;
    std::vector<unsigned> inv(nsp); // 840^-1 mod q
    for (int i = 4; i < nsp; i++) {
        u64 q = pr[i], b = 840 % q, r = 1;
        for (u64 e = q - 2; e; e >>= 1) {
            if (e & 1)
                r = r * b % q;
            b = b * b % q;
        }
        inv[i] = r;
    }
    const u64 SEG = 1 << 16, c0 = lo / 840 / SEG, c1 = hi / 840 / SEG;
    std::atomic<u64> next(c0);
    std::vector<Stats> st(nt);
    std::vector<std::thread> th;
    for (int t = 0; t < nt; t++)
        th.emplace_back([&, t] {
            std::vector<unsigned char> seg(SEG);
            for (u64 ch; (ch = next++) <= c1;) {
                u64 s0 = ch * SEG;
                for (int r : R6) {
                    memset(seg.data(), 1, SEG);
                    for (int i = 4; i < nsp; i++) { // 2,3,5,7 never divide 840i+r
                        u64 q = pr[i], k = (q - (u64)(r % q) * inv[i] % q) % q; // q | 840k+r
                        k = s0 + (k + q - s0 % q) % q;
                        if (840 * k + r == q)
                            k += q;
                        for (k -= s0; k < SEG; k += q)
                            seg[k] = 0;
                    }
                    for (u64 k = 0; k < SEG; k++) {
                        u64 p = 840 * (s0 + k) + r;
                        if (seg[k] && p > lo && p <= hi && p > 1)
                            st[t].add(p, firstHit(p, p > exact));
                    }
                }
            }
        });
    for (auto &x : th)
        x.join();
    Stats &A = st[0];
    for (int t = 1; t < nt; t++) {
        for (int d = 0; d < 13; d++)
            for (int j = 0; j < RMAX + 2; j++)
                if (st[t].h[d][j]) {
                    if (!A.h[d][j] || st[t].first[d][j] < A.first[d][j])
                        A.first[d][j] = st[t].first[d][j];
                    A.h[d][j] += st[t].h[d][j];
                }
        A.big.insert(A.big.end(), st[t].big.begin(), st[t].big.end());
    }
    std::sort(A.big.begin(), A.big.end());
    printf("primes p in (%llu,%llu], p = 1,121,169,289,361,529 mod 840; exact first round for p <= "
           "%llu\n",
           lo, hi, exact);
    for (int d = 6; d < 13; d++) {
        u64 tot = 0;
        for (int j = 0; j < RMAX + 2; j++)
            tot += A.h[d][j];
        if (!tot)
            continue;
        printf("decade p <= 1e%d (and > 1e%d unless first decade): %llu primes\n", d, d - 1, tot);
        for (int j = 0; j < RMAX + 2; j++)
            if (A.h[d][j])
                printf(j ? "  round %2d: %10llu   first p=%llu\n"
                         : "  <=8 (not resolved, round %d): %10llu   first p=%llu\n",
                       j, A.h[d][j], A.first[d][j]);
    }
    printf("all p with first combined round >= 9 (%zu):  p  combined  first_x first_m first_z   "
           "(%d means none up to %d)\n",
           A.big.size(), RMAX + 1, RMAX);
    for (auto &b : A.big)
        printf("  %llu  %d   %d %d %d\n", b.first, b.second, firstRoute(b.first, 0),
               firstRoute(b.first, 1), firstRoute(b.first, 2));
}
