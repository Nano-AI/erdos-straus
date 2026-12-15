// The nested test for primes p = 1 mod 4: some g >= 1 for which the least
// positive residue r of -p modulo 4g divides 4g+1. A success gives
// 4/p = 1/(ga) + 1/(gac) + 1/(pgc) with a = (p+r)/(4g), c = (4g+1)a/r - 1.
// Prints every failure and each record for the least g.
//
// Build:  cc -O2 -o nested_search nested_search.c
// Usage:  ./nested_search 100000000
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    long N = argc > 1 ? atol(argv[1]) : 1000000;
    char *s = malloc(N + 1);
    memset(s, 1, N + 1);
    s[0] = s[1] = 0;
    for (long i = 2; i * i <= N; i++)
        if (s[i])
            for (long j = i * i; j <= N; j += i)
                s[j] = 0;
    long fails = 0, best = 0, count = 0;
    double sum = 0;
    for (long p = 5; p <= N; p += 4) {
        if (!s[p])
            continue;
        count++;
        long found = 0;
        // g > (p+1)/2 would need r = 4g-p > p+1 to divide p+1.
        for (long g = 1; 4 * g <= 2 * p + 2; g++) {
            long m = 4 * g, r = m - p % m;
            if (r != m && (m + 1) % r == 0) {
                found = g;
                break;
            }
        }
        if (!found) {
            fails++;
            printf("FAIL %ld\n", p);
        } else {
            sum += found;
            if (found > best) {
                best = found;
                printf("record: p=%ld least g=%ld r=%ld\n", p, found, 4 * found - p % (4 * found));
            }
        }
    }
    printf("primes 1 mod 4 up to %ld: %ld, failures %ld, mean least g %.2f\n", N, count, fails,
           sum / count);
    return fails != 0;
}
