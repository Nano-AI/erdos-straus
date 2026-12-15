module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
An explicit extrapolator on [0,1/2] for polynomials of degree ≤ k.
Newton's formula gives signed weights of total variation at most 8^k,
including the constant case k = 0.
-/
public section
noncomputable section
namespace ErdosStraus.Joint.Extrapolate
open Finset

@[expose] def node (k j : ℕ) : ℝ := (j : ℝ) / (2*k)

@[expose] def coeff (k i j : ℕ) : ℝ :=
  ((2*k).choose i : ℝ) * ((-1:ℝ)^(i-j) * (i.choose j : ℝ))

theorem node_range {k i j : ℕ} (hi : i ∈ range (k+1)) (hj : j ∈ range (i+1)) :
    0 ≤ node k j ∧ node k j ≤ 1/2 := by
  have le : j ≤ k := by simp at hi hj; omega
  unfold node
  refine ⟨by positivity,?_⟩
  by_cases hk : k = 0
  · simp [hk]
  have jk : (j : ℝ) ≤ k := by exact_mod_cast le
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 2*k)).mpr (by linarith)

private theorem integers {n k : ℕ} (hn : n ≤ k) :
    ∑ i ∈ range (k+1), ∑ j ∈ range (i+1), coeff k i j * (j:ℝ)^n = (2*(k:ℝ))^n := by
  have e := shift_eq_sum_fwdDiff_iter (1 : ℝ) (fun r => r^n) (2*k) 0
  rw [← sum_subset (range_mono (show k+1 ≤ 2*k+1 by omega)) (by
    intro i _ hi
    have lt : n < i := by simp only [mem_range] at hi; omega
    rw [fwdDiff_iter_pow_eq_zero_of_lt lt,Pi.zero_apply,smul_zero])] at e
  simp only [fwdDiff_iter_eq_sum_shift,zsmul_eq_mul,nsmul_eq_mul,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,mul_one,zero_add,
    Nat.cast_mul,Nat.cast_ofNat,mul_sum,←mul_assoc] at e
  simpa only [coeff,←mul_assoc] using e.symm

theorem powers {k n : ℕ} (hn : n ≤ k) :
    ∑ i ∈ range (k+1), ∑ j ∈ range (i+1), coeff k i j * node k j ^ n = 1 := by
  by_cases h : k = 0
  · subst k
    obtain rfl : n = 0 := by omega
    simp [coeff]
  simp only [node,div_pow,←mul_div_assoc,←sum_div]
  rw [integers hn,div_self (by positivity)]

theorem variation (k : ℕ) :
    ∑ i ∈ range (k+1), ∑ j ∈ range (i+1), |coeff k i j| ≤ (8:ℝ)^k := by
  have row (i : ℕ) : ∑ j ∈ range (i+1), |coeff k i j| =
      ((2*k).choose i : ℝ)*2^i := by
    simp only [coeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,
      ←mul_sum,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [row]
  calc
    _ ≤ ∑ i ∈ range (k+1), ((2*k).choose i : ℝ)*2^k := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by simp at hi; omega)) (by positivity)
    _ ≤ ∑ i ∈ range (2*k+1), ((2*k).choose i : ℝ)*2^k := by
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = _ := by
      rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,
        pow_mul,←mul_pow]
      norm_num

@[expose] def mix (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range (k+1), ∑ j ∈ range (i+1), coeff k i j * f (node k j)

theorem mix_sum {ι : Type*} (s : Finset ι) (f : ℝ → ι → ℝ) (k : ℕ) :
    mix k (fun t => ∑ a ∈ s, f t a) = ∑ a ∈ s, mix k (fun t => f t a) := by
  simp only [mix,mul_sum]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := s)]

theorem mix_bound {k : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (bound : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → |f t| ≤ c) :
    |mix k f| ≤ 8^k * c := by
  unfold mix
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (variation k) hc)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  have e := node_range hi hj
  exact mul_le_mul_of_nonneg_left (bound _ e.1 e.2) (abs_nonneg _)

/-- Evaluation at one of a product of affine factors in powers of t.
The degree budget is the sum over active coordinates. -/
theorem mix_product {ι : Type*} (s : Finset ι) (a c : ι → ℝ) (b : ι → ℕ)
    {k : ℕ} (small : ∑ i ∈ s, b i ≤ k) :
    mix k (fun t => ∏ i ∈ s, (t ^ b i * a i + c i)) =
      ∏ i ∈ s, (a i + c i) := by
  classical
  simp only [prod_add]
  rw [mix_sum]
  apply sum_congr rfl
  intro u hu
  have le : ∑ i ∈ u, b i ≤ k := le_trans
    (sum_le_sum_of_subset (mem_powerset.mp hu)) small
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum,mix,←mul_assoc,←sum_mul]
  rw [powers le,one_mul]

end ErdosStraus.Joint.Extrapolate
