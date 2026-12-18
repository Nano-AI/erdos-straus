# Identity cover programs

Exploratory scripts whose outputs are quoted in [nested.md](../nested.md#why-the-table-of-identities-stops-at-7). Nothing here is proved in Lean. The "missing class" lists rest on hand reductions cross-checked by brute force. Run from this folder with `python3 -B`. No script uses an absolute path: the drivers call `e1` and `e7` in their own folder, so compile those here first with `cc -O2 -o e1 e1.c` and `cc -O2 -o e7 e7.c`.

* `step0.py`: checks that every solution for each prime p < 2000 is of Type I or Type II (about a minute).
* `esid.py`, `esid7.py`: the four and the three further identity families of Elsholtz and Tao, with self-checks when run directly.
* `handcheck.py`: verifies the two Type II identities for 2 and 6 mod 11 on explicit n.
* `lvl1.c`: `./lvl1 B` lists first-level classes for the four families by brute force up to parameter product B.
* `lvl1exact.py [LMAX]`, `lvl1seven.py [LMAX]`: complete first-level lists for four and seven families; `lvl1seven.py brute B` checks the reductions.
* `diff23.py L B`: compares `lvl1exact` with brute force for one prime L.
* `e1.c`, `e7.c`: read n from stdin and print every identity of the four or the three further families with parameter product at most B that covers n.
* `e.py B PER`, `e7.py B PER`: sampled n in each class mod 11, with four and with seven families.
* `g.py B PER 11,13 "2,2;2,7"`: sampled n in prescribed classes modulo the listed primes, e.g. `g.py 200000 300 11,13 "2,2;2,7;6,4"` and `g.py 30000 300 17 "5;7"`.
* `g2.py [check B]`: all identities with 11 and 13 to at most the first power, and the pairs they cover; `g2b.py` lists them per pair and also reads `g1.out`, a saved output of `g.py` that is not kept here.
* `salez.py B [r55 ...]`: calibration against Salez's table at modulus 1320.
