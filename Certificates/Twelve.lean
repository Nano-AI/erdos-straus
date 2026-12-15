import ErdosStraus.CheckRound
import ErdosStraus.PairFilter
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-! Standalone kernel certificate. The four searches first succeed at
round 12 for this prime. Each Lucas certificate lists a primitive root,
the prime powers in n−1 and their proofs. Run after lake build with
lake env lean Certificates/Twelve.lean. -/
namespace ErdosStraus.Twelve
open ErdosStraus.CheckRound
open scoped NumberTheorySymbols
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev P : ℕ := 51586428721

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p2128153 : Nat.Prime 2128153 :=
  lucas 10 [(2, 3), (3, 1), (13, 1), (19, 1), (359, 1)]
    ⟨p2,p3,p13,p19,p359,trivial⟩ (by decide +kernel)
private theorem p51586428721 : Nat.Prime 51586428721 :=
  lucas 43 [(2, 4), (3, 1), (5, 1), (101, 1), (2128153, 1)]
    ⟨p2,p3,p5,p101,p2128153,trivial⟩ (by decide +kernel)
private theorem p601 : Nat.Prime 601 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p9907 : Nat.Prime 9907 :=
  lucas 2 [(2, 1), (3, 1), (13, 1), (127, 1)]
    ⟨p2,p3,p13,p127,trivial⟩ (by decide +kernel)
private theorem p1129399 : Nat.Prime 1129399 :=
  lucas 6 [(2, 1), (3, 1), (19, 1), (9907, 1)]
    ⟨p2,p3,p19,p9907,trivial⟩ (by decide +kernel)
private theorem p41269142977 : Nat.Prime 41269142977 :=
  lucas 5 [(2, 6), (3, 1), (101, 1), (2128153, 1)]
    ⟨p2,p3,p101,p2128153,trivial⟩ (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p1201 : Nat.Prime 1201 :=
  lucas 11 [(2, 4), (3, 1), (5, 2)]
    ⟨p2,p3,p5,trivial⟩ (by decide +kernel)
private theorem p82494289 : Nat.Prime 82494289 :=
  lucas 7 [(2, 4), (3, 4), (53, 1), (1201, 1)]
    ⟨p2,p3,p53,p1201,trivial⟩ (by decide +kernel)
private theorem p6448303591 : Nat.Prime 6448303591 :=
  lucas 6 [(2, 1), (3, 1), (5, 1), (101, 1), (2128153, 1)]
    ⟨p2,p3,p5,p101,p2128153,trivial⟩ (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p593 : Nat.Prime 593 := by norm_num
private theorem p3559 : Nat.Prime 3559 :=
  lucas 3 [(2, 1), (3, 1), (593, 1)]
    ⟨p2,p3,p593,trivial⟩ (by decide +kernel)
private theorem p42709 : Nat.Prime 42709 :=
  lucas 6 [(2, 2), (3, 1), (3559, 1)]
    ⟨p2,p3,p3559,trivial⟩ (by decide +kernel)
private theorem p1348664803 : Nat.Prime 1348664803 :=
  lucas 2 [(2, 1), (3, 1), (19, 1), (277, 1), (42709, 1)]
    ⟨p2,p3,p19,p277,p42709,trivial⟩ (by decide +kernel)
private theorem p8091988819 : Nat.Prime 8091988819 :=
  lucas 2 [(2, 1), (3, 1), (1348664803, 1)]
    ⟨p2,p3,p1348664803,trivial⟩ (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p727 : Nat.Prime 727 := by norm_num
private theorem p2717527 : Nat.Prime 2717527 :=
  lucas 3 [(2, 1), (3, 1), (7, 1), (89, 1), (727, 1)]
    ⟨p2,p3,p7,p89,p727,trivial⟩ (by decide +kernel)
private theorem p27175271 : Nat.Prime 27175271 :=
  lucas 7 [(2, 1), (5, 1), (2717527, 1)]
    ⟨p2,p5,p2717527,trivial⟩ (by decide +kernel)
private theorem p313 : Nat.Prime 313 := by norm_num
private theorem p5009 : Nat.Prime 5009 :=
  lucas 3 [(2, 4), (313, 1)]
    ⟨p2,p313,trivial⟩ (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p16193 : Nat.Prime 16193 :=
  lucas 5 [(2, 6), (11, 1), (23, 1)]
    ⟨p2,p11,p23,trivial⟩ (by decide +kernel)
private theorem p619037144653 : Nat.Prime 619037144653 :=
  lucas 13 [(2, 2), (3, 1), (51586428721, 1)]
    ⟨p2,p3,p51586428721,trivial⟩ (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p2357 : Nat.Prime 2357 :=
  lucas 2 [(2, 2), (19, 1), (31, 1)]
    ⟨p2,p19,p31,trivial⟩ (by decide +kernel)
private theorem p961657 : Nat.Prime 961657 :=
  lucas 5 [(2, 3), (3, 1), (17, 1), (2357, 1)]
    ⟨p2,p3,p17,p2357,trivial⟩ (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  lucas 2 [(2, 2), (5, 1), (53, 1)]
    ⟨p2,p5,p53,trivial⟩ (by decide +kernel)
private theorem p1693357 : Nat.Prime 1693357 :=
  lucas 2 [(2, 2), (3, 1), (7, 1), (19, 1), (1061, 1)]
    ⟨p2,p3,p7,p19,p1061,trivial⟩ (by decide +kernel)
private theorem p47413997 : Nat.Prime 47413997 :=
  lucas 2 [(2, 2), (7, 1), (1693357, 1)]
    ⟨p2,p7,p1693357,trivial⟩ (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p3209 : Nat.Prime 3209 :=
  lucas 3 [(2, 3), (401, 1)]
    ⟨p2,p401,trivial⟩ (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  lucas 2 [(2, 2), (3, 2), (31, 1)]
    ⟨p2,p3,p31,trivial⟩ (by decide +kernel)
private theorem p20107 : Nat.Prime 20107 :=
  lucas 2 [(2, 1), (3, 2), (1117, 1)]
    ⟨p2,p3,p1117,trivial⟩ (by decide +kernel)
private theorem p20131289257 : Nat.Prime 20131289257 :=
  lucas 5 [(2, 3), (3, 1), (13, 1), (3209, 1), (20107, 1)]
    ⟨p2,p3,p13,p3209,p20107,trivial⟩ (by decide +kernel)
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p829 : Nat.Prime 829 := by norm_num
private theorem p49741 : Nat.Prime 49741 :=
  lucas 2 [(2, 2), (3, 1), (5, 1), (829, 1)]
    ⟨p2,p3,p5,p829,trivial⟩ (by decide +kernel)
private theorem p497411 : Nat.Prime 497411 :=
  lucas 2 [(2, 1), (5, 1), (49741, 1)]
    ⟨p2,p5,p49741,trivial⟩ (by decide +kernel)
private theorem p221845307 : Nat.Prime 221845307 :=
  lucas 2 [(2, 1), (223, 1), (497411, 1)]
    ⟨p2,p223,p497411,trivial⟩ (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  lucas 3 [(2, 4), (5, 1), (89, 1)]
    ⟨p2,p5,p89,trivial⟩ (by decide +kernel)
private theorem p85453 : Nat.Prime 85453 :=
  lucas 2 [(2, 2), (3, 1), (7121, 1)]
    ⟨p2,p3,p7121,trivial⟩ (by decide +kernel)
private theorem p341813 : Nat.Prime 341813 :=
  lucas 2 [(2, 2), (85453, 1)]
    ⟨p2,p85453,trivial⟩ (by decide +kernel)
private theorem p4785383 : Nat.Prime 4785383 :=
  lucas 5 [(2, 1), (7, 1), (341813, 1)]
    ⟨p2,p7,p341813,trivial⟩ (by decide +kernel)
private theorem p389 : Nat.Prime 389 := by norm_num
private theorem p839 : Nat.Prime 839 := by norm_num
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p8363 : Nat.Prime 8363 :=
  lucas 2 [(2, 1), (37, 1), (113, 1)]
    ⟨p2,p37,p113,trivial⟩ (by decide +kernel)
private theorem p38212169423 : Nat.Prime 38212169423 :=
  lucas 5 [(2, 1), (7, 1), (389, 1), (839, 1), (8363, 1)]
    ⟨p2,p7,p389,p839,p8363,trivial⟩ (by decide +kernel)
private theorem p18401 : Nat.Prime 18401 :=
  lucas 3 [(2, 5), (5, 2), (23, 1)]
    ⟨p2,p5,p23,trivial⟩ (by decide +kernel)
private theorem p827 : Nat.Prime 827 := by norm_num
private theorem p11579 : Nat.Prime 11579 :=
  lucas 2 [(2, 1), (7, 1), (827, 1)]
    ⟨p2,p7,p827,trivial⟩ (by decide +kernel)
private theorem p23159 : Nat.Prime 23159 :=
  lucas 11 [(2, 1), (11579, 1)]
    ⟨p2,p11579,trivial⟩ (by decide +kernel)
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p135851 : Nat.Prime 135851 :=
  lucas 2 [(2, 1), (5, 2), (11, 1), (13, 1), (19, 1)]
    ⟨p2,p5,p11,p13,p19,trivial⟩ (by decide +kernel)
private theorem p238826059 : Nat.Prime 238826059 :=
  lucas 2 [(2, 1), (3, 1), (293, 1), (135851, 1)]
    ⟨p2,p3,p293,p135851,trivial⟩ (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p6863 : Nat.Prime 6863 :=
  lucas 5 [(2, 1), (47, 1), (73, 1)]
    ⟨p2,p47,p73,trivial⟩ (by decide +kernel)
private theorem p19436017 : Nat.Prime 19436017 :=
  lucas 5 [(2, 4), (3, 1), (59, 1), (6863, 1)]
    ⟨p2,p3,p59,p6863,trivial⟩ (by decide +kernel)
private theorem p194360171 : Nat.Prime 194360171 :=
  lucas 2 [(2, 1), (5, 1), (19436017, 1)]
    ⟨p2,p5,p19436017,trivial⟩ (by decide +kernel)
private theorem p35373551123 : Nat.Prime 35373551123 :=
  lucas 5 [(2, 1), (7, 1), (13, 1), (194360171, 1)]
    ⟨p2,p7,p13,p194360171,trivial⟩ (by decide +kernel)
private theorem p929 : Nat.Prime 929 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p341123 : Nat.Prime 341123 :=
  lucas 2 [(2, 1), (17, 1), (79, 1), (127, 1)]
    ⟨p2,p17,p79,p127,trivial⟩ (by decide +kernel)
private theorem p682247 : Nat.Prime 682247 :=
  lucas 5 [(2, 1), (341123, 1)]
    ⟨p2,p341123,trivial⟩ (by decide +kernel)
private theorem p4093483 : Nat.Prime 4093483 :=
  lucas 2 [(2, 1), (3, 1), (682247, 1)]
    ⟨p2,p3,p682247,trivial⟩ (by decide +kernel)
private theorem p283 : Nat.Prime 283 := by norm_num
private theorem p348556951 : Nat.Prime 348556951 :=
  lucas 3 [(2, 1), (3, 2), (5, 2), (7, 1), (17, 1), (23, 1), (283, 1)]
    ⟨p2,p3,p5,p7,p17,p23,p283,trivial⟩ (by decide +kernel)
private theorem p1444420004189 : Nat.Prime 1444420004189 :=
  lucas 2 [(2, 2), (7, 1), (51586428721, 1)]
    ⟨p2,p7,p51586428721,trivial⟩ (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1033 : Nat.Prime 1033 :=
  lucas 5 [(2, 3), (3, 1), (43, 1)]
    ⟨p2,p3,p43,trivial⟩ (by decide +kernel)
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p2203 : Nat.Prime 2203 :=
  lucas 5 [(2, 1), (3, 1), (367, 1)]
    ⟨p2,p3,p367,trivial⟩ (by decide +kernel)
private theorem p13219 : Nat.Prime 13219 :=
  lucas 3 [(2, 1), (3, 1), (2203, 1)]
    ⟨p2,p3,p2203,trivial⟩ (by decide +kernel)
private theorem p3304751 : Nat.Prime 3304751 :=
  lucas 7 [(2, 1), (5, 3), (13219, 1)]
    ⟨p2,p5,p13219,trivial⟩ (by decide +kernel)
private theorem p348208393867 : Nat.Prime 348208393867 :=
  lucas 2 [(2, 1), (3, 1), (17, 1), (1033, 1), (3304751, 1)]
    ⟨p2,p3,p17,p1033,p3304751,trivial⟩ (by decide +kernel)
private theorem p3224151797 : Nat.Prime 3224151797 :=
  lucas 2 [(2, 2), (17, 1), (47413997, 1)]
    ⟨p2,p17,p47413997,trivial⟩ (by decide +kernel)
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p1811 : Nat.Prime 1811 :=
  lucas 6 [(2, 1), (5, 1), (181, 1)]
    ⟨p2,p5,p181,trivial⟩ (by decide +kernel)
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p6113 : Nat.Prime 6113 :=
  lucas 3 [(2, 5), (191, 1)]
    ⟨p2,p191,trivial⟩ (by decide +kernel)
private theorem p28960802089 : Nat.Prime 28960802089 :=
  lucas 11 [(2, 3), (3, 1), (109, 1), (1811, 1), (6113, 1)]
    ⟨p2,p3,p109,p1811,p6113,trivial⟩ (by decide +kernel)
private theorem p34171 : Nat.Prime 34171 :=
  lucas 2 [(2, 1), (3, 1), (5, 1), (17, 1), (67, 1)]
    ⟨p2,p3,p5,p17,p67,trivial⟩ (by decide +kernel)
private theorem p14923 : Nat.Prime 14923 :=
  lucas 2 [(2, 1), (3, 2), (829, 1)]
    ⟨p2,p3,p829,trivial⟩ (by decide +kernel)
private theorem p59693 : Nat.Prime 59693 :=
  lucas 2 [(2, 2), (14923, 1)]
    ⟨p2,p14923,trivial⟩ (by decide +kernel)
private theorem p4298869063 : Nat.Prime 4298869063 :=
  lucas 3 [(2, 1), (3, 2), (238826059, 1)]
    ⟨p2,p3,p238826059,trivial⟩ (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p1069 : Nat.Prime 1069 :=
  lucas 6 [(2, 2), (3, 1), (89, 1)]
    ⟨p2,p3,p89,trivial⟩ (by decide +kernel)
private theorem p653 : Nat.Prime 653 := by norm_num
private theorem p3919 : Nat.Prime 3919 :=
  lucas 3 [(2, 1), (3, 1), (653, 1)]
    ⟨p2,p3,p653,trivial⟩ (by decide +kernel)
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p2593 : Nat.Prime 2593 :=
  lucas 7 [(2, 5), (3, 4)]
    ⟨p2,p3,trivial⟩ (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  lucas 13 [(2, 1), (5, 2), (47, 1)]
    ⟨p2,p5,p47,trivial⟩ (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  lucas 5 [(2, 1), (2351, 1)]
    ⟨p2,p2351,trivial⟩ (by decide +kernel)
private theorem p150460417103 : Nat.Prime 150460417103 :=
  lucas 5 [(2, 1), (31, 1), (199, 1), (2593, 1), (4703, 1)]
    ⟨p2,p31,p199,p2593,p4703,trivial⟩ (by decide +kernel)
private theorem p587 : Nat.Prime 587 := by norm_num
private theorem p2251 : Nat.Prime 2251 :=
  lucas 7 [(2, 1), (3, 2), (5, 3)]
    ⟨p2,p3,p5,trivial⟩ (by decide +kernel)
private theorem p36017 : Nat.Prime 36017 :=
  lucas 3 [(2, 4), (2251, 1)]
    ⟨p2,p2251,trivial⟩ (by decide +kernel)
private theorem p439 : Nat.Prime 439 := by norm_num
private theorem p1301 : Nat.Prime 1301 :=
  lucas 2 [(2, 2), (5, 2), (13, 1)]
    ⟨p2,p5,p13,trivial⟩ (by decide +kernel)
private theorem p88469 : Nat.Prime 88469 :=
  lucas 2 [(2, 2), (17, 1), (1301, 1)]
    ⟨p2,p17,p1301,trivial⟩ (by decide +kernel)
private theorem p187587013531 : Nat.Prime 187587013531 :=
  lucas 3 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (439, 1), (88469, 1)]
    ⟨p2,p3,p5,p7,p23,p439,p88469,trivial⟩ (by decide +kernel)
private theorem p50296768003 : Nat.Prime 50296768003 :=
  lucas 2 [(2, 1), (3, 2), (13, 1), (101, 1), (2128153, 1)]
    ⟨p2,p3,p13,p101,p2128153,trivial⟩ (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  lucas 2 [(2, 1), (5, 2), (101, 1)]
    ⟨p2,p5,p101,trivial⟩ (by decide +kernel)
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p14029 : Nat.Prime 14029 :=
  lucas 6 [(2, 2), (3, 1), (7, 1), (167, 1)]
    ⟨p2,p3,p7,p167,trivial⟩ (by decide +kernel)
private theorem p992046707 : Nat.Prime 992046707 :=
  lucas 2 [(2, 1), (7, 1), (5051, 1), (14029, 1)]
    ⟨p2,p7,p5051,p14029,trivial⟩ (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  lucas 17 [(2, 1), (5, 2), (23, 1)]
    ⟨p2,p5,p23,trivial⟩ (by decide +kernel)
private theorem p2555221 : Nat.Prime 2555221 :=
  lucas 6 [(2, 2), (3, 1), (5, 1), (37, 1), (1151, 1)]
    ⟨p2,p3,p5,p37,p1151,trivial⟩ (by decide +kernel)
private theorem p45993979 : Nat.Prime 45993979 :=
  lucas 10 [(2, 1), (3, 2), (2555221, 1)]
    ⟨p2,p3,p2555221,trivial⟩ (by decide +kernel)
private theorem p30264038183 : Nat.Prime 30264038183 :=
  lucas 5 [(2, 1), (7, 1), (47, 1), (45993979, 1)]
    ⟨p2,p7,p47,p45993979,trivial⟩ (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p557 : Nat.Prime 557 := by norm_num
private theorem p88007 : Nat.Prime 88007 :=
  lucas 5 [(2, 1), (79, 1), (557, 1)]
    ⟨p2,p79,p557,trivial⟩ (by decide +kernel)
private theorem p554554108751 : Nat.Prime 554554108751 :=
  lucas 11 [(2, 1), (5, 4), (71, 2), (88007, 1)]
    ⟨p2,p5,p71,p88007,trivial⟩ (by decide +kernel)

theorem p_prime : P.Prime := p51586428721

-- The six classes cover the first ten rounds. In round eleven use
-- P ≡ 25 (mod 44), which gives the same Jacobi symbol as 25.
theorem no_pair {j : ℕ} (lo : 0 < j) (hi : j ≤ 11) : ¬ PairRoute P j := by
  by_cases h : j ≤ 10
  · exact no_small_pair p_prime (by decide) (by decide) (by decide) lo h
  have hj : j = 11 := by omega
  subst j
  intro hit
  have bad := pair_nonresidue p_prime (by decide) lo (by decide) hit
  have op : Odd P := Nat.odd_iff.mpr (by decide)
  rw [jacobiSym.mod_right' 11 op, show P % (4*11) = 25 by decide] at bad
  norm_num at bad

private theorem miss1 : ¬ DepthHit P 1 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [19, 601, 1129399] [5, 41269142977] [7, 67, 82494289]
    ⟨p19,p601,p1129399,trivial⟩
    ⟨p5,p41269142977,trivial⟩
    ⟨p7,p67,p82494289,trivial⟩
  all_goals decide +kernel

private theorem miss2 : ¬ DepthHit P 2 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [2, 6448303591] [3, 17, 8091988819] [2, 11, 151, 27175271]
    ⟨p2,p6448303591,trivial⟩
    ⟨p3,p17,p8091988819,trivial⟩
    ⟨p2,p11,p151,p27175271,trivial⟩
  all_goals decide +kernel

private theorem miss3 : ¬ DepthHit P 3 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [3, 53, 5009, 16193] [619037144653] [3, 3, 37, 443, 961657]
    ⟨p3,p53,p5009,p16193,trivial⟩
    ⟨p619037144653,trivial⟩
    ⟨p3,p3,p37,p443,p961657,trivial⟩
  all_goals decide +kernel

private theorem miss4 : ¬ DepthHit P 4 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [2, 2, 2, 2, 17, 47413997] [41, 20131289257] [2, 2, 2, 109, 221845307]
    ⟨p2,p2,p2,p2,p17,p47413997,trivial⟩
    ⟨p41,p20131289257,trivial⟩
    ⟨p2,p2,p2,p109,p221845307,trivial⟩
  all_goals decide +kernel

private theorem miss5 : ¬ DepthHit P 5 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [5, 7, 7, 11, 4785383] [3, 3, 3, 38212169423] [5, 5, 23, 18401, 23159]
    ⟨p5,p7,p7,p11,p4785383,trivial⟩
    ⟨p3,p3,p3,p38212169423,trivial⟩
    ⟨p5,p5,p23,p18401,p23159,trivial⟩
  all_goals decide +kernel

private theorem miss6 : ¬ DepthHit P 6 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [2, 3, 3, 3, 238826059] [5, 7, 35373551123] [2, 3, 13, 929, 4093483]
    ⟨p2,p3,p3,p3,p238826059,trivial⟩
    ⟨p5,p7,p35373551123,trivial⟩
    ⟨p2,p3,p13,p929,p4093483,trivial⟩
  all_goals decide +kernel

private theorem miss7 : ¬ DepthHit P 7 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [37, 348556951] [1444420004189] [348208393867]
    ⟨p37,p348556951,trivial⟩
    ⟨p1444420004189,trivial⟩
    ⟨p348208393867,trivial⟩
  all_goals decide +kernel

private theorem miss8 : ¬ DepthHit P 8 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [2, 2, 3224151797] [3, 19, 28960802089] [2, 2, 7, 7, 34171, 59693]
    ⟨p2,p2,p3224151797,trivial⟩
    ⟨p3,p19,p28960802089,trivial⟩
    ⟨p2,p2,p7,p7,p34171,p59693,trivial⟩
  all_goals decide +kernel

private theorem miss9 : ¬ DepthHit P 9 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [3, 4298869063] [13, 13, 43, 61, 1069, 3919] [3, 150460417103]
    ⟨p3,p4298869063,trivial⟩
    ⟨p13,p13,p43,p61,p1069,p3919,trivial⟩
    ⟨p3,p150460417103,trivial⟩
  all_goals decide +kernel

private theorem miss10 : ¬ DepthHit P 10 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [2, 5, 61, 587, 36017] [11, 187587013531] [2, 5, 50296768003]
    ⟨p2,p5,p61,p587,p36017,trivial⟩
    ⟨p11,p187587013531,trivial⟩
    ⟨p2,p5,p50296768003,trivial⟩
  all_goals decide +kernel

private theorem miss11 : ¬ DepthHit P 11 := by
  apply miss p_prime (by decide) (by decide) (by decide) (no_pair (by decide) (by decide))
    [13, 992046707] [3, 5, 5, 30264038183] [554554108751]
    ⟨p13,p992046707,trivial⟩
    ⟨p3,p5,p5,p30264038183,trivial⟩
    ⟨p554554108751,trivial⟩
  all_goals decide +kernel

theorem first_eleven_fail {j : ℕ} (lo : 1 ≤ j) (hi : j ≤ 11) : ¬ DepthHit P j := by
  have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact miss1
  · exact miss2
  · exact miss3
  · exact miss4
  · exact miss5
  · exact miss6
  · exact miss7
  · exact miss8
  · exact miss9
  · exact miss10
  · exact miss11

theorem twelfth_works : DepthHit P 12 := by
  refine Or.inl ⟨14177202254050857623,9081422231742598572264,by decide,by decide,?_⟩
  exact (fractions_iff (n := P) (x := P/4+12) (y := 14177202254050857623)
    (z := 9081422231742598572264) (by decide) (by decide) (by decide) (by decide)).mpr
      (by decide)

theorem still_solvable : Solvable P := depth_hit_sound (by decide) (by decide) twelfth_works

#print axioms p_prime
#print axioms first_eleven_fail
#print axioms twelfth_works
#print axioms still_solvable
end ErdosStraus.Twelve
