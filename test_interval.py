"""Black-box checks of the GMP interval sieve against the original equation."""

from collections import Counter
import csv
import io
from math import isqrt
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest

from research.products import square_step
from search import solutions_at


def prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p)+1))


def direct(n):
    """All sorted triples, with no assumption about their type or step."""
    for p in range(n+1, 2*n+1):
        if p % 4 != 1 or not prime(p):
            continue
        for x in range(p//4+1, 3*p//4+1):
            for y, z, _, _ in solutions_at(p, x):
                yield p, x, y, z


class IntervalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cxx = shutil.which(os.environ.get("CXX", "c++"))
        if cxx is None:
            raise unittest.SkipTest("C++ compiler unavailable")
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.binary = Path(folder.name)/"interval_sieve"
        include, libs = [], ["-lgmpxx", "-lgmp"]
        for prefix in (Path("/opt/homebrew"), Path("/usr/local")):
            if (prefix/"include/gmpxx.h").exists():
                include = ["-isystem", str(prefix/"include")]
                libs.insert(0, "-L"+str(prefix/"lib"))
                break
        command = [cxx, "-std=c++17", "-O2", *include]
        link = [*libs, "-o", str(cls.binary)]
        probe = subprocess.run(command+["-x", "c++", "-"]+link, text=True,
                               input="#include <gmpxx.h>\nint main(){mpz_class v(1);return v==0;}",
                               capture_output=True)
        if probe.returncode:
            raise unittest.SkipTest("GMP C++ toolchain unavailable: "+probe.stderr[:300])
        source = Path(__file__).with_name("interval_sieve.cpp")
        subprocess.run(command+[str(source)]+link, check=True)

    def report(self, n, mode):
        out = subprocess.check_output([self.binary, str(n), mode], text=True)
        return csv.reader(io.StringIO(out))

    def test_exact_listing(self):
        for n in (1, 2, 3, 5, 8, 31, 64, 128, 256, 512, 777):
            with self.subTest(n=n):
                triples = self.report(n, "--triples")
                self.assertEqual(next(triples), ["p", "type", "x", "y", "z", "s"])
                got, counts = [], Counter()
                for p, kind, x, y, z, s in triples:
                    p, x, y, z, s = map(int, (p, x, y, z, s))
                    self.assertTrue(0 < x < y < z and z % p == 0)
                    self.assertEqual(4*x*y*z, p*(x*y+x*z+y*z))
                    self.assertEqual(kind, "I" if y % p else "II")
                    if kind == "I":
                        self.assertEqual((x*(z//p)) % y, 0)
                        self.assertEqual(s, square_step(x*(z//p)//y))
                    else:
                        self.assertEqual(s, y//p)
                    counts[p, kind] += 1
                    got.append((p, x, y, z))
                self.assertCountEqual(got, direct(n))
                summary = self.report(n, "--counts")
                self.assertEqual(next(summary), ["p", "I", "II"])
                self.assertEqual([tuple(map(int, row)) for row in summary],
                                 [(p, counts[p, "I"], counts[p, "II"])
                                  for p in range(n+1, 2*n+1) if p % 4 == 1 and prime(p)])

    def test_direct_y_scan(self):
        # Independent scan in the coordinates of the original surface.
        # This test never lists divisors or factors the residual denominator.
        intervals = [2**k for k in range(10)]
        got = []
        rows = Counter()
        for n in intervals:
            triples = self.report(n, "--triples")
            next(triples)
            for p, kind, x, y, z, s in triples:
                p, x, y, z, s = map(int, (p, x, y, z, s))
                got.append((p, x, y, z))
                rows["II" if kind == "II" else
                     "direct" if 4*x-p <= 2*s else "inverse"] += 1
        want = []
        for p in range(5, 1025, 4):
            if not prime(p):
                continue
            for x in range(p//4+1, 3*p//4+1):
                q, b = 4*x-p, p*x
                for y in range(max(x, b//q)+1, 2*b//q+1):
                    z, r = divmod(b*y, q*y-b)
                    if r == 0 and y < z:
                        want.append((p, x, y, z))
        self.assertCountEqual(got, want)
        self.assertEqual(len({p for p, _, _, _ in want}), 83)
        self.assertEqual(rows, {"direct": 1215, "inverse": 244, "II": 709})

    def test_all_small_matches(self):
        # Try each 3 mod 4 integer. This also checks the repeated-prime and
        # two-root extensions and that multiple generation paths give one hit.
        n = 2048
        rows = self.report(n, "--matches")
        self.assertEqual(next(rows), ["s", "D", "w"])
        got = [tuple(map(int, row)) for row in rows]
        want = []
        for m in range(1, n+1):
            if any(m % (a*a) == 0 for a in range(2, isqrt(m)+1)):
                continue
            for d in range(1, n//m+1):
                s = m*d
                h = 4*s*d+1
                want.extend((s, d, w) for w in range(3, 2*s+1, 4) if h % w == 0)
        self.assertEqual(len(want), 14700)
        self.assertCountEqual(got, want)
        self.assertTrue({27, 75, 231} <= {w for _, _, w in got})

    def test_bad_inputs(self):
        for args in ([], ["0"], ["-1"], ["9x"], [str(2**30)], ["22", "--other"]):
            proc = subprocess.run([self.binary, *args], capture_output=True)
            self.assertEqual(proc.returncode, 2)
            self.assertIn(b"Usage:", proc.stderr)


if __name__ == "__main__":
    unittest.main()
