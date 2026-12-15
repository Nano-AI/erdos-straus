module

public import ErdosStraus.Mixed
public import ErdosStraus.PointwisePower
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Two encodings of a mixed row. Each stores one positive integer and
four ranks of divisors. For at least one of the encodings the cube of
the positive integer is at most 64 times the square of the product.
-/
public section
noncomputable section
namespace ErdosStraus.Mixed
open Pointwise (rank envelope height rank_lt rank_inj)
open Finset
abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ

@[expose] def limit (T : ℕ) := Nat.nthRoot 3 (64*T^2)

@[expose] def keys (T : ℕ) : Finset Key :=
  let F := range (envelope (height T))
  range (limit T+1) ×ˢ F ×ˢ F ×ˢ F ×ˢ F

theorem mem_keys {T n i j k l : ℕ} : (n,i,j,k,l) ∈ keys T ↔
    n ≤ limit T ∧ i < envelope (height T) ∧ j < envelope (height T) ∧
      k < envelope (height T) ∧ l < envelope (height T) := by
  simp [keys]

namespace Row
variable (r : Row) {T : ℕ}

abbrev big := r.b*r.a*r.L
abbrev smallKey := r.b*r.j
abbrev test := r.L*r.b^2-1
abbrev factors := (r.b^2+r.j)*(r.d^2+r.j)

theorem bound : r.big*r.d < 4*r.t := by
  have h := Nat.le_mul_of_pos_right r.a r.right.pa
  calc
    _ = r.a*r.L*r.U := by unfold U big; ring
    _ ≤ r.A*r.L*r.U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ < _ := r.small

theorem big_cube (h : r.t ≤ r.d^3) : r.big^3 ≤ 64*r.t^2 := by
  apply Nat.le_of_mul_le_mul_right _ r.pt
  calc
    _ ≤ r.big^3*r.d^3 := Nat.mul_le_mul_left _ h
    _ = (r.big*r.d)^3 := (mul_pow _ _ _).symm
    _ ≤ (4*r.t)^3 := Nat.pow_le_pow_left r.bound.le _
    _ = _ := by ring

theorem small_cube (h : r.d^3 ≤ r.t) : r.smallKey^3 ≤ 64*r.t^2 := by
  have le : r.smallKey ≤ r.d^2 := by
    apply Nat.le_of_mul_le_mul_right _ r.pt
    calc
      _ = r.b*(r.j*r.t) := mul_assoc _ _ _
      _ ≤ r.b*r.U^2 := Nat.mul_le_mul_left _ (by rw [← r.jt]; omega)
      _ = r.b^3*r.d^2 := by unfold U; ring
      _ ≤ r.t*r.d^2 := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left r.bd.le _).trans h)
      _ = _ := mul_comm _ _
  calc
    _ ≤ (r.d^2)^3 := Nat.pow_le_pow_left le _
    _ = (r.d^3)^2 := by ring
    _ ≤ r.t^2 := Nat.pow_le_pow_left h _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem split (le : r.t ≤ T) : r.big ≤ limit T ∨ r.smallKey ≤ limit T := by
  have b := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left le 2)
  unfold limit
  rw [Nat.le_nthRoot_iff (by decide),Nat.le_nthRoot_iff (by decide)]
  rcases le_total r.t (r.d^3) with h | h
  · exact .inl ((r.big_cube h).trans b)
  · exact .inr ((r.small_cube h).trans b)

theorem test_pos : 0 < r.test := by
  have h : 4 ≤ r.L*r.b^2 := r.coeff.trans (Nat.le_mul_of_pos_right _ (pow_pos r.left.pb _))
  exact Nat.sub_pos_of_lt (by omega)

theorem test_le : r.test ≤ 4*r.t := by
  have b : r.L*r.b^2 ≤ r.big*r.d := by
    calc
      _ = r.b*1*r.L*r.b := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r.left.pa)) r.bd.le
  exact (Nat.sub_le _ _).trans (b.trans r.bound.le)

theorem big_pos : 0 < r.big := Nat.mul_pos (Nat.mul_pos r.left.pb r.left.pa) r.pL
theorem small_pos : 0 < r.smallKey := Nat.mul_pos r.left.pb r.pj
theorem b_div_big : r.b ∣ r.big := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
theorem a_div_big : r.a ∣ r.big := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
theorem b_div_small : r.b ∣ r.smallKey := dvd_mul_right _ _
theorem factors_pos : 0 < r.factors :=
  Nat.mul_pos (Nat.add_pos_right _ r.pj) (Nat.add_pos_right _ r.pj)

theorem height_two (le : r.t ≤ T) : 4*r.t^2 ≤ height T := by
  have p := r.pt.trans_le le
  exact Nat.mul_le_mul (by decide : 4 ≤ 36)
    ((Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right p (by decide)))

theorem height_one (le : r.t ≤ T) : 4*r.t ≤ height T :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _)).trans (r.height_two le)

theorem factors_le (le : r.t ≤ T) : r.factors ≤ height T := by
  have j := r.j_lt.le.trans r.b_sq
  calc
    _ ≤ (r.t+r.t)*(r.t+r.t) := Nat.mul_le_mul (Nat.add_le_add r.b_sq j) (Nat.add_le_add r.d_sq j)
    _ = 4*r.t^2 := by ring
    _ ≤ _ := r.height_two le

@[expose] def firstKey : Key := (r.big,rank r.big r.b,rank r.big r.a,rank r.test r.h,rank r.t r.d)
@[expose] def secondKey : Key := (r.smallKey,rank r.smallKey r.b,rank (r.b^2+r.j) r.d,
  rank r.factors r.A,rank (r.b+r.c) r.h)

theorem first_mem (le : r.t ≤ T) (h : r.big ≤ limit T) : r.firstKey ∈ keys T := by
  have b := (Nat.le_mul_of_pos_right r.big r.right.pb).trans (r.bound.le.trans (r.height_one le))
  exact mem_keys.mpr ⟨h,rank_lt r.b_div_big r.big_pos b,rank_lt r.a_div_big r.big_pos b,
    rank_lt r.h_div r.test_pos (r.test_le.trans (r.height_one le)),
    rank_lt r.db r.pt (le.trans (Pointwise.le_height T))⟩

theorem dh : r.h ∣ r.b+r.c := ⟨r.a, r.first.trans (mul_comm _ _)⟩

theorem second_mem (le : r.t ≤ T) (h : r.smallKey ≤ limit T) : r.secondKey ∈ keys T := by
  have j := r.j_lt.le.trans r.b_sq
  have b : r.b ≤ r.t := Nat.le_mul_of_pos_right _ r.left.pc
  have f : r.smallKey ≤ height T := (Nat.mul_le_mul b j).trans (by
    rw [← pow_two]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (r.height_two le))
  have u := r.height_one le
  have m := r.b_sq
  have a := r.left.bound
  have p := r.pt
  exact mem_keys.mpr ⟨h,rank_lt r.b_div_small r.small_pos f,
    rank_lt r.d_div (Nat.add_pos_right _ r.pj) (by omega),
    rank_lt r.A_div r.factors_pos (r.factors_le le),
    rank_lt r.dh (add_pos r.left.pb r.left.pc) (by unfold t at *; omega)⟩

end Row
end ErdosStraus.Mixed
