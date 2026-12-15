// Independent bounded check of the three search windows for primes in the
// six Mordell classes. Compile with c++ -O3 -std=c++17 stress_windows.cpp.
// Usage: ./a.out LOWER UPPER ROUNDS [first]   (LOWER,UPPER], 1..15 rounds.
// Use multiplier_search.py to reconstruct and verify the witnesses.
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = std::uint64_t;
static std::vector<unsigned> primes;

static void sieve(unsigned top) {
    std::vector<bool> composite(top + 1);
    for (U q = 2; q <= top; ++q) {
        if (composite[q]) continue;
        primes.push_back(q);
        for (U t = q*q; t <= top; t += q) composite[t] = true;
    }
}

static bool prime(U p) {
    for (U q : primes) {
        if (q*q > p) break;
        if (p % q == 0) return false;
    }
    return true;
}

enum class Test { X, Last, Multiplier };

// Each bit r records an attainable divisor residue. The first and last
// denominator tests use divisors of b², the multiplier test uses b itself.
static bool works(U b, unsigned mod, Test test) {
    U target = 0;
    if (test == Test::Multiplier) {
        // mod=4m. The prime p exceeds m+1, so 4mp+1 cannot be a square:
        // (2j+1)^2=4mp+1 would imply p divides j or j+1 and m >= p-1.
        const auto m = mod/4;
        for (unsigned r = 3; r < mod; r += 4) {
            unsigned y = (r+1)/4;
            if (y*y % m == 0) target |= U(1) << r;
        }
    } else {
        target = U(1) << ((mod - b%mod) % mod);
        // For 4k-1, the inverse of 4 is k.
        if (test == Test::X) target |= U(1) << (mod - (mod+1)/4);
    }
    U seen = U(1) << 1;
    if (target & seen) return true;
    for (U q : primes) {
        if (q*q > b) {
            if (b == 1) break;
            q = b;
        }
        if (b%q) continue;
        unsigned e = 0;
        do { ++e; b /= q; } while (b%q == 0);
        if (test != Test::Multiplier) e *= 2;
        unsigned f = q%mod;
        // Extend every old divisor by this prime 1..e times.
        U layer = seen;
        while (e--) {
            U shifted = 0;
            while (layer) {
                unsigned r = __builtin_ctzll(layer);
                shifted |= U(1) << ((r*f)%mod);
                layer &= layer-1;
            }
            if (target & shifted) return true;
            layer = shifted & ~seen;
            if (!layer) break;
            seen |= shifted;
        }
        if (b == 1) break;
    }
    return false;
}

static bool hit(U p, unsigned j) {
    unsigned a = 4*j-1;
    return works((p+a)/4, a, Test::X)
        || works((p*a+1)/4, a, Test::Last)
        || works(4*j*p+1, 4*j, Test::Multiplier);
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) return 2;
    U lo = std::stoull(argv[1]), hi = std::stoull(argv[2]);
    auto cap = std::stoull(argv[3]);
    if (hi <= lo || hi > 1000000000000ULL || cap < 1 || cap > 15
        || (argc == 5 && std::string(argv[4]) != "first")) return 2;
    sieve(static_cast<unsigned>(std::sqrt(4*cap*hi+1))+2);
    std::array<U,17> counts{};
    std::array<U,17> first{};
    for (U base = lo/840*840; base <= hi; base += 840) {
        for (auto r : {1,121,169,289,361,529}) {
            U p = base+r;
            if (p <= lo || p > hi || p <= 1) continue;
            // In first-miss mode early positives may be skipped before
            // primality testing. All reported misses are still prime.
            if (argc == 5 && hit(p,1)) continue;
            if (!prime(p)) continue;
            unsigned j = argc == 5 ? 2 : 1;
            while (j <= cap && !hit(p,j)) ++j;
            if (++counts[j] == 1) first[j] = p;
            if (j > cap && argc == 5) {
                std::cout << "First miss at p=" << p << " after " << cap << " rounds\n";
                return 0;
            }
        }
    }
    if (argc == 5) std::cout << "No miss in requested interval\n";
    else for (unsigned j=1; j <= cap+1; ++j)
        std::cout << (j>cap ? "misses" : std::to_string(j)) << " " << counts[j]
                  << " first " << first[j] << '\n';
}
