// Exact interval listing for the Erdos-Straus equation, primes p = 1 mod 4.
// Build with C++17 and GMP. See research/interval.md for the proof and commands.
// All search keys are bounded by 2N. No matched divisor is removed from a row.
#include <gmpxx.h>
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <exception>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = unsigned long;
using Wide = __uint128_t;
using List = std::vector<Word>;
static_assert(sizeof(Word) >= 8, "This implementation needs a 64-bit unsigned long.");

std::string decimal(Wide v) {
    std::string s;
    do {
        s.push_back(static_cast<char>('0' + v % 10));
        v /= 10;
    } while (v);
    std::reverse(s.begin(), s.end());
    return s;
}

struct Row {
    Word s, D, value;       // s = M*D, M squarefree, value = 4*s*D+1
    List roots;             // only prime matches 3 mod 4 within the row's bound
};

// Integer remainder tree. The moduli need not be pairwise coprime.
// Recomputing subtree products saves space at a logarithmic time cost.
mpz_class product(const List& a, Word lo, Word hi) {
    if (hi - lo <= 12) {
        mpz_class z = 1;
        for (Word i = lo; i < hi; ++i) z *= a[i];
        return z;
    }
    const Word mid = lo + (hi - lo) / 2;
    return product(a, lo, mid) * product(a, mid, hi);
}

void dividing(const mpz_class& z, const List& a, Word lo, Word hi, List& found) {
    if (hi - lo <= 12) {
        for (Word i = lo; i < hi; ++i)
            if (mpz_divisible_ui_p(z.get_mpz_t(), a[i])) found.push_back(a[i]);
        return;
    }
    const Word mid = lo + (hi - lo) / 2;
    auto visit = [&](Word l, Word h) {
        const mpz_class m = product(a, l, h);
        if (z < m) dividing(z, a, l, h, found);
        else {
            const mpz_class residue = z % m;
            dividing(residue, a, l, h, found);
        }
    };
    visit(lo, mid);
    visit(mid, hi);
}

// The bucket contains only rows divisible by the current w. A candidate is
// w*r, r prime and r not dividing w. At a nonempty node the composite query
// w*r | product is exactly the OR of the individual queries on its leaves.
// Rows are sorted by s so a cutoff boundary meets at most one node per level.
class Router {
    const std::vector<Row>& rows;
    const List& ids;
    std::vector<List>& next;

    mpz_class weight(Word lo, Word hi) const {
        if (hi - lo <= 16) {
            mpz_class z = 1;
            for (Word i = lo; i < hi; ++i) z *= rows[ids[i]].value;
            return z;
        }
        const Word mid = lo + (hi - lo) / 2;
        return weight(lo, mid) * weight(mid, hi);
    }

    void route(Word lo, Word hi, const List& candidates) {
        if (candidates.empty() || lo == hi) return;
        const Word upper = 2 * rows[ids[hi-1]].s;
        if (candidates.front() > upper) return;
        if (hi - lo <= 12) {
            for (Word i = lo; i < hi; ++i) {
                const auto& row = rows[ids[i]];
                for (Word q : candidates) {
                    if (q > 2 * row.s) break;
                    if (row.value % q == 0) next[q].push_back(ids[i]);
                }
            }
            return;
        }
        auto first_cut = std::upper_bound(candidates.begin(), candidates.end(),
                                          2 * rows[ids[lo]].s);
        auto last_cut = std::upper_bound(first_cut, candidates.end(), upper);
        List live;
        if (first_cut != candidates.begin())
            dividing(weight(lo, hi), candidates, 0, first_cut - candidates.begin(), live);
        // Pass boundary candidates down untested. Each whole-node test concerns
        // only rows for which that modulus is a legal small candidate.
        live.insert(live.end(), first_cut, last_cut);
        const Word mid = lo + (hi - lo) / 2;
        route(lo, mid, live);
        route(mid, hi, live);
    }

public:
    Router(const std::vector<Row>& rs, const List& is, std::vector<List>& output)
        : rows(rs), ids(is), next(output) {}

    void extend(Word w, const List& primes) {
        if (ids.empty()) return;
        const Word limit = 2 * rows[ids.back()].s;
        List candidates;
        for (Word r : primes) {
            if (r > limit / w) break;
            const Word q = w*r;
            if (w % r != 0) candidates.push_back(q);
            else {
                // Extra powers cannot be detected by that OR test.
                for (Word i : ids) {
                    if (q <= 2*rows[i].s && rows[i].value % q == 0)
                        next[q].push_back(i);
                }
            }
        }
        // GMP stores mpz sizes in signed ints. A block has at most 2^28
        // rows of at most 62 bits, even at the largest supported N. Since
        // the block length is at least N/4, this costs O(log N) blocks.
        const Word block = std::max(Word(1)<<16, next.size()/8 + 1);
        for (Word lo = 0; lo < ids.size(); lo += block)
            route(lo, std::min(lo+block, ids.size()), candidates);
    }
};

Word inverse(Word a, Word modulus) {
    mpz_class inv, x(a), m(modulus);
    if (!mpz_invert(inv.get_mpz_t(), x.get_mpz_t(), m.get_mpz_t()))
        throw std::logic_error("nonunit shift");
    return inv.get_ui();
}

struct Sieve {
    enum class Output { summary, triples, matches, counts };
    const Word N;
    const Output output;
    std::vector<bool> prime, squarefree;
    List one, three;
    std::vector<Row> rows;
    List countI, countII;
    Word matches = 0;

    explicit Sieve(Word n, Output mode)
        : N(n), output(mode), prime(2*N+1, true), squarefree(N+1, true),
          countI(2*N+1), countII(2*N+1) {
        prime[0] = prime[1] = false;
        for (Word r = 2; r*r <= 2*N; ++r) {
            if (!prime[r]) continue;
            for (Word k = r*r; k <= 2*N; k += r) prime[k] = false;
            for (Word k = r*r; k <= N; k += r*r) squarefree[k] = false;
        }
        for (Word r = 3; r <= 2*N; r += 2)
            if (prime[r]) (r%4 == 1 ? one : three).push_back(r);
    }

    template<class Callback>
    void progression(Word step, Word modulus, Word negative, Callback visit) {
        const Word start = std::max(N+1, 2*step+1);
        const Word first = start + (modulus - (start+negative)%modulus) % modulus;
        for (Word p = first; p <= 2*N; p += modulus)
            if (prime[p] && p%4 == 1) visit(p);
    }

    void emit(Word p, bool typeI, Word s, Wide x, Wide y, Wide z) {
        if (!(0 < x && x < y && y < z && x < p && (y%p != 0) == typeI && z%p == 0))
            throw std::logic_error("invalid solution order or type");
        ++(typeI ? countI : countII)[p];
        if (output == Output::triples)
            std::cout << p << ',' << (typeI ? "I" : "II") << ',' << decimal(x)
                      << ',' << decimal(y) << ',' << decimal(z) << ',' << s << '\n';
    }

    void mark(const Row& row, Word w) {
        const Word s = row.s, d = s*row.D;
        ++matches;
        if (output == Output::matches)
            std::cout << s << ',' << row.D << ',' << w << '\n';
        // Direct q=w. The progression enforces w ≤ 2s < p.
        progression(s, 4*s, w, [&](Word p) {
            const Word x = (p+w)/4;
            const Wide k = (x+Wide(p)*d)/w;
            emit(p, true, s, x, (x*k)/d, p*k);
        });
        // Complementary q>2s. Compare by cross multiplication, avoid H/w.
        // If both divisors are small both are handled by the direct branch.
        if (row.value <= 2*s*w) return;
        progression(s, 4*s, inverse(w, 4*s), [&](Word p) {
            if (row.value >= p*w) return;
            const Word k = (p*w+1)/4;
            const Word x = (k+d)/w;
            emit(p, true, s, x, (Wide(x)*k)/d, Wide(p)*k);
        });
    }

    void products() {
        for (Word M = 1; M <= N; ++M) {
            if (!squarefree[M]) continue;
            for (Word D = 1; D <= N/M; ++D) {
                const Word s = M*D;
                rows.push_back({s, D, 4*s*D+1, {}});
            }
        }
        std::sort(rows.begin(), rows.end(), [](const Row& x, const Row& y) {
            return x.s != y.s ? x.s < y.s : x.D < y.D;
        });
        std::vector<List> buckets(2*N+1);
        {
            List all(rows.size());
            std::iota(all.begin(), all.end(), Word(0));
            Router(rows, all, buckets).extend(1, three);
        }
        for (Word r : three)
            for (Word i : buckets[r]) rows[i].roots.push_back(r);

        // A 3 mod 4 divisor starts at one root, then gains primes 1 mod 4
        // and pairs of primes 3 mod 4. Repetition is permitted in both cases.
        for (Word w = 3; w <= 2*N; w += 4) {
            List ids;
            ids.swap(buckets[w]);
            if (ids.empty()) continue;
            std::sort(ids.begin(), ids.end());
            ids.erase(std::unique(ids.begin(), ids.end()), ids.end());
            Router(rows, ids, buckets).extend(w, one);
            for (Word i : ids) {
                const Row& row = rows[i];
                mark(row, w);
                const List& rs = row.roots;
                const Word maxpair = 2*row.s / w;
                for (Word a = 0; a < rs.size() && rs[a]*rs[a] <= maxpair; ++a)
                    for (Word b = a; b < rs.size() && rs[a]*rs[b] <= maxpair; ++b) {
                        const Word q = w*rs[a]*rs[b];
                        if (row.value % q == 0) buckets[q].push_back(i);
                    }
            }
        }
    }

    void splits() {
        for (Word a = 1; a <= N; ++a)
            for (Word b = 1; b <= N/a; ++b) {
                if (std::gcd(a,b) != 1) continue;
                for (Word c = 1; c <= N/(a*b); ++c) {
                    const Word s = a*b*c, e = a*a*c, f = b*b*c, R = 4*s-1;
                    progression(s, R, 4*e, [&](Word p) {
                        const Wide numerator = Wide(p)*f+s;
                        if (numerator <= R*s) return;
                        const Word x = (p*s+e)/R;
                        emit(p, false, s, x, p*s, p*(numerator/R));
                    });
                }
            }
    }

    void run() {
        if (output == Output::triples) std::cout << "p,type,x,y,z,s\n";
        if (output == Output::matches) std::cout << "s,D,w\n";
        if (output == Output::counts) std::cout << "p,I,II\n";
        products();
        splits();
        Word primes = 0, missing = 0;
        Wide I = 0, II = 0;
        for (Word p = 5; p <= 2*N; p += 4) {
            if (p <= N || !prime[p]) continue;
            ++primes;
            I += countI[p];
            II += countII[p];
            if (countI[p] == 0 && countII[p] == 0) {
                ++missing;
                std::cerr << "Unmarked prime " << p << '\n';
            }
            if (output == Output::counts)
                std::cout << p << ',' << countI[p] << ',' << countII[p] << '\n';
        }
        if (output == Output::summary)
            std::cout << "N=" << N << " primes1mod4=" << primes << " rows=" << rows.size()
                      << " matches=" << matches << " I=" << decimal(I) << " II=" << decimal(II)
                      << " unmarked=" << missing << '\n';
    }
};
} // namespace

int main(int argc, char** argv) {
    using Mode = Sieve::Output;
    auto usage = [] {
        std::cerr << "Usage: interval_sieve N [--triples|--matches|--counts]\n"
                     "Primes p = 1 mod 4 in (N,2N]. Use 1 <= N < 2^30.\n";
        return 2;
    };
    if (argc < 2 || argc > 3) return usage();
    Word n = 0;
    const char* end = argv[1]+std::char_traits<char>::length(argv[1]);
    auto parsed = std::from_chars(argv[1],end,n);
    if (parsed.ec != std::errc() || parsed.ptr != end || n == 0 || n >= (Word(1)<<30))
        return usage();
    Mode mode = Mode::summary;
    if (argc == 3) {
        const std::string arg(argv[2]);
        if (arg == "--triples") mode = Mode::triples;
        else if (arg == "--matches") mode = Mode::matches;
        else if (arg == "--counts") mode = Mode::counts;
        else return usage();
    }
    try {
        Sieve(n, mode).run();
    } catch (const std::exception& err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
}
