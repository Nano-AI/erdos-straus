module

public import ErdosStraus.TowerTable
import ErdosStraus.CheckRound
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
Two divisors give a complete infinite example in a remaining residue
class. The common numerator 12 already covers 1, 2, 3 and 4.
-/
public section
namespace ErdosStraus.Tower.Example
open ErdosStraus.CheckRound

abbrev P : ℕ := 1381949587201

theorem prime : Nat.Prime P := by
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h313 : Nat.Prime 313 := by norm_num
  exact lucas 11 [(2,8),(3,1),(5,2),(7,2),(13,1),(19,2),(313,1)]
    ⟨h2,h3,h5,h7,h13,h19,h313,trivial⟩ (by decide +kernel)

private theorem divisors : Supply P 12 13 2 1 := by
  let q (i : Fin 2) := if i.val = 0 then 536483 else 2391947
  refine ⟨q,?_,?_⟩
  · intro i j h
    unfold q at h
    split at h <;> split at h <;> omega
  · intro i
    unfold q
    split <;> unfold Admissible P <;> decide +kernel

theorem all_exponents : P.Prime ∧ P%840 = 1 ∧ Towers P 4 2 := by
  refine ⟨prime,by decide,of_divisors (L := 12) (v := 13) prime (by decide) (by decide) ?_ ?_⟩
  · intro m hm le
    interval_cases m <;> decide
  · intro n _
    apply divisors.congr
    unfold base
    split
    · exact Nat.ModEq.refl _
    · have u : P ≡ 1 [MOD 13*12] := by decide
      simpa only [one_pow] using u.pow n

end ErdosStraus.Tower.Example
