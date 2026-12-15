module

public import ErdosStraus.CoordinateDigits
import ErdosStraus.CheckRound
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
Height sixteen is an actual limit to extending the same-entry theorem.
Both examples have least nonresidue 67. In the second example even the
integrality assumption on the quadratic recurrence fails.
-/
public section
namespace ErdosStraus.Coordinate.Sixteen
open ErdosStraus.CheckRound
open scoped NumberTheorySymbols

set_option maxHeartbeats 4000000

-- Each Lucas certificate is checked by the kernel, including the
-- complete factorization of n-1 into primes checked on preceding lines.
private theorem prime1 : Nat.Prime 2 := by norm_num
private theorem prime2 : Nat.Prime 3 := by norm_num
private theorem prime3 : Nat.Prime 5 := by norm_num
private theorem prime4 : Nat.Prime 7 := by norm_num
private theorem prime5 : Nat.Prime 47 := by norm_num
private theorem prime7 : Nat.Prime 19 := by norm_num
private theorem prime8 : Nat.Prime 131 := by norm_num
private theorem prime10 : Nat.Prime 307 := by norm_num
private theorem prime9 : Nat.Prime 1229 :=
  lucas 2 [(2, 2), (307, 1)]
    ⟨prime1,prime10,trivial⟩ (by decide +kernel)
private theorem prime6 : Nat.Prime 581206391 :=
  lucas 23 [(2, 1), (5, 1), (19, 2), (131, 1), (1229, 1)]
    ⟨prime1,prime3,prime7,prime8,prime9,trivial⟩ (by decide +kernel)
private theorem prime0 : Nat.Prime 45892056633361 :=
  lucas 67 [(2, 4), (3, 1), (5, 1), (7, 1), (47, 1), (581206391, 1)]
    ⟨prime1,prime2,prime3,prime4,prime5,prime6,trivial⟩ (by decide +kernel)
private theorem prime12 : Nat.Prime 17 := by norm_num
private theorem prime14 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 661 :=
  lucas 2 [(2, 2), (3, 1), (5, 1), (11, 1)]
    ⟨prime1,prime2,prime3,prime14,trivial⟩ (by decide +kernel)
private theorem prime16 : Nat.Prime 13 := by norm_num
private theorem prime15 : Nat.Prime 859 :=
  lucas 2 [(2, 1), (3, 1), (11, 1), (13, 1)]
    ⟨prime1,prime2,prime14,prime16,trivial⟩ (by decide +kernel)
private theorem prime18 : Nat.Prime 37 := by norm_num
private theorem prime19 : Nat.Prime 379 :=
  lucas 2 [(2, 1), (3, 3), (7, 1)]
    ⟨prime1,prime2,prime4,trivial⟩ (by decide +kernel)
private theorem prime21 : Nat.Prime 281 := by norm_num
private theorem prime20 : Nat.Prime 563 :=
  lucas 2 [(2, 1), (281, 1)]
    ⟨prime1,prime21,trivial⟩ (by decide +kernel)
private theorem prime24 : Nat.Prime 1327 :=
  lucas 3 [(2, 1), (3, 1), (13, 1), (17, 1)]
    ⟨prime1,prime2,prime16,prime12,trivial⟩ (by decide +kernel)
private theorem prime23 : Nat.Prime 23887 :=
  lucas 3 [(2, 1), (3, 2), (1327, 1)]
    ⟨prime1,prime2,prime24,trivial⟩ (by decide +kernel)
private theorem prime22 : Nat.Prime 95549 :=
  lucas 2 [(2, 2), (23887, 1)]
    ⟨prime1,prime23,trivial⟩ (by decide +kernel)
private theorem prime26 : Nat.Prime 67 := by norm_num
private theorem prime28 : Nat.Prime 29 := by norm_num
private theorem prime29 : Nat.Prime 31 := by norm_num
private theorem prime27 : Nat.Prime 134851 :=
  lucas 2 [(2, 1), (3, 1), (5, 2), (29, 1), (31, 1)]
    ⟨prime1,prime2,prime3,prime28,prime29,trivial⟩ (by decide +kernel)
private theorem prime31 : Nat.Prime 109 := by norm_num
private theorem prime33 : Nat.Prime 113 := by norm_num
private theorem prime32 : Nat.Prime 55823 :=
  lucas 5 [(2, 1), (13, 1), (19, 1), (113, 1)]
    ⟨prime1,prime16,prime7,prime33,trivial⟩ (by decide +kernel)
private theorem prime36 : Nat.Prime 601 :=
  lucas 7 [(2, 3), (3, 1), (5, 2)]
    ⟨prime1,prime2,prime3,trivial⟩ (by decide +kernel)
private theorem prime35 : Nat.Prime 3607 :=
  lucas 5 [(2, 1), (3, 1), (601, 1)]
    ⟨prime1,prime2,prime36,trivial⟩ (by decide +kernel)
private theorem prime34 : Nat.Prime 57713 :=
  lucas 3 [(2, 4), (3607, 1)]
    ⟨prime1,prime35,trivial⟩ (by decide +kernel)
private theorem prime38 : Nat.Prime 2003 :=
  lucas 5 [(2, 1), (7, 1), (11, 1), (13, 1)]
    ⟨prime1,prime4,prime14,prime16,trivial⟩ (by decide +kernel)
private theorem prime42 : Nat.Prime 41 := by norm_num
private theorem prime41 : Nat.Prime 2789 :=
  lucas 2 [(2, 2), (17, 1), (41, 1)]
    ⟨prime1,prime12,prime42,trivial⟩ (by decide +kernel)
private theorem prime40 : Nat.Prime 33469 :=
  lucas 2 [(2, 2), (3, 1), (2789, 1)]
    ⟨prime1,prime2,prime41,trivial⟩ (by decide +kernel)
private theorem prime44 : Nat.Prime 37991 :=
  lucas 7 [(2, 1), (5, 1), (29, 1), (131, 1)]
    ⟨prime1,prime3,prime28,prime8,trivial⟩ (by decide +kernel)
private theorem prime43 : Nat.Prime 75983 :=
  lucas 5 [(2, 1), (37991, 1)]
    ⟨prime1,prime44,trivial⟩ (by decide +kernel)
private theorem prime39 : Nat.Prime 20344600217 :=
  lucas 3 [(2, 3), (33469, 1), (75983, 1)]
    ⟨prime1,prime40,prime43,trivial⟩ (by decide +kernel)
private theorem prime37 : Nat.Prime 11410065585702281 :=
  lucas 3 [(2, 3), (5, 1), (7, 1), (2003, 1), (20344600217, 1)]
    ⟨prime1,prime3,prime4,prime38,prime39,trivial⟩ (by decide +kernel)
private theorem prime30 : Nat.Prime 609038923420399036636590790793 :=
  lucas 3 [(2, 3), (19, 1), (109, 1), (55823, 1), (57713, 1), (11410065585702281, 1)]
    ⟨prime1,prime7,prime31,prime32,prime34,prime37,trivial⟩ (by decide +kernel)
private theorem prime25 : Nat.Prime 561273056730030351165112502919536245063 :=
  lucas 3 [(2, 1), (3, 1), (17, 1), (67, 1), (134851, 1), (609038923420399036636590790793, 1)]
    ⟨prime1,prime2,prime12,prime26,prime27,prime30,trivial⟩ (by decide +kernel)
private theorem prime17 : Nat.Prime 14395560763003797703441663344733682387139894592776143 :=
  lucas 5 [(2, 1), (17, 1), (37, 1), (379, 1), (563, 1), (95549, 1), (561273056730030351165112502919536245063, 1)]
    ⟨prime1,prime12,prime18,prime19,prime20,prime22,prime25,trivial⟩ (by decide +kernel)
private theorem prime11 : Nat.Prime 210098969785813479811292222132766416991909019334050656139781929 :=
  lucas 73 [(2, 3), (3, 3), (7, 1), (17, 1), (661, 1), (859, 1), (14395560763003797703441663344733682387139894592776143, 1)]
    ⟨prime1,prime2,prime4,prime12,prime13,prime15,prime17,trivial⟩ (by decide +kernel)

abbrev P : ℕ := 45892056633361
abbrev R : ℕ := 210098969785813479811292222132766416991909019334050656139781929

theorem primes : Nat.Prime P ∧ Nat.Prime R := ⟨prime0,prime11⟩

theorem least_nonresidues :
    (∀ i : ℕ, 0 < i → i < 67 → J((i : ℤ) | P) = 1 ∧ J((i : ℤ) | R) = 1) ∧
    J(67 | P) = -1 ∧ J(67 | R) = -1 := by
  constructor
  · intro i h b
    interval_cases i <;> norm_num [P,R]
  · norm_num [P,R]

end ErdosStraus.Coordinate.Sixteen
