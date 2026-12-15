module

public import ErdosStraus.JointCylinder
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
Finite moment bounds for the load at one prime. The earlier coordinates
supply a CRT label. Every tuple of compatible test classes determines
one class modulo the least common multiple of their earlier parts.
No independence of the tests is required.
-/
public section
noncomputable section
namespace ErdosStraus.Joint.Sequential.Process
open Finset
open scoped BigOperators Classical

variable {n : ℕ} {D : Fin n → Type} [∀ i, Fintype (D i)]
variable {ι : Type} [Fintype ι]

private theorem joint_class {J : Type} [Fintype J] (u : J → ℕ) {a b : ℕ}
    (h : ∀ j, a ≡ b [MOD u j]) : a ≡ b [MOD univ.lcm u] := by
  rcases le_total a b with ab|ba
  · exact (Nat.modEq_iff_dvd' ab).mpr (lcm_dvd fun j _ =>
      (Nat.modEq_iff_dvd' ab).mp (h j))
  · exact ((Nat.modEq_iff_dvd' ba).mpr (lcm_dvd fun j _ =>
      (Nat.modEq_iff_dvd' ba).mp (h j).symm)).symm

variable (P : Process D) (k : ℕ) (z : Point D → ℕ)

/-- A bound on the mass of any one class at each relevant modulus. -/
@[expose] def ClassBound (S : Finset ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ d ∈ S, ∀ b, P.integral k (fun x => flag (z x ≡ b [MOD d])) ≤ K d

theorem tuple_bound {J : Type} [Fintype J] (u a : J → ℕ)
    {S : Finset ℕ} {K : ℕ → ℝ} (cap : P.ClassBound k z S K) (mem : univ.lcm u ∈ S) :
    P.integral k (fun x => flag (∀ j, z x ≡ a j [MOD u j])) ≤ K (univ.lcm u) := by
  by_cases ex : ∃ y, ∀ j, z y ≡ a j [MOD u j]
  · obtain ⟨y,hy⟩ := ex
    refine le_trans ?_ (cap _ mem (z y))
    apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg _ _)
    by_cases h : ∀ j, z x ≡ a j [MOD u j]
    · have eq := joint_class u (fun j => (h j).trans (hy j).symm)
      simp [flag,h,eq]
    simp only [flag,h,↓reduceIte]
    exact (flag_bounds _).1
  · refine le_trans ?_ (cap _ mem 0)
    apply expect_le_expect
    intro x _
    have h := not_exists.mp ex x
    apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg _ _)
    simp only [flag,h,↓reduceIte]
    exact (flag_bounds _).1

@[expose] def classLoad (u a : ι → ℕ) (c : ι → ℝ) (x : Point D) :=
  ∑ i, c i * flag (z x ≡ a i [MOD u i])

private theorem prod_flag {J : Type} [Fintype J] (b : J → Prop) :
    ∏ j, flag (b j) = flag (∀ j, b j) := by
  by_cases h : ∀ j, b j
  · simp [flag,h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ j) (by simp [flag,hj])]
    simp only [flag,h,↓reduceIte]

theorem load_expansion (u a : ι → ℕ) (c : ι → ℝ) (m : ℕ) :
    P.integral k (fun x => (classLoad z u a c x)^m) =
      ∑ t : Fin m → ι, (∏ j, c (t j)) *
        P.integral k (fun x => flag (∀ j, z x ≡ a (t j) [MOD u (t j)])) := by
  unfold integral classLoad
  simp only [Fintype.sum_pow,prod_mul_distrib,mul_sum,expect_sum_comm]
  apply sum_congr rfl
  intro t _
  rw [mul_expect]
  apply expect_congr rfl
  intro x _
  simp only [prod_flag]
  exact mul_left_comm _ _ _

/-- A common multiple may be used in place of the lcm for the
nonnegative upper sum. This separates out the sum over divisors. -/
theorem lcm_moment (u a : ι → ℕ) (c : ι → ℝ) (m : ℕ)
    (positive : ∀ i, 0 ≤ c i)
    {S : Finset ℕ} {K : ℕ → ℝ} (nonneg : ∀ d ∈ S, 0 ≤ K d)
    (cap : P.ClassBound k z S K) (mem : ∀ t : Fin m → ι, univ.lcm (u ∘ t) ∈ S) :
    P.integral k (fun x => (classLoad z u a c x)^m) ≤
      ∑ d ∈ S, K d * (∑ i, if u i ∣ d then c i else 0)^m := by
  rw [P.load_expansion]
  simp only [Fintype.sum_pow,mul_sum]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro t _
  let d := univ.lcm (u ∘ t)
  have dv (j : Fin m) : u (t j) ∣ d :=
    dvd_lcm (f := u ∘ t) (mem_univ j)
  have step := P.tuple_bound k z (u ∘ t) (a ∘ t) cap (mem t)
  refine (mul_le_mul_of_nonneg_left step (prod_nonneg (s := univ)
    (f := fun j => c (t j)) (fun j _ => positive _))).trans ?_
  refine le_trans ?_ (single_le_sum (a := d) ?_ (mem t))
  · simp only [d,show ∀ j, u (t j) ∣ univ.lcm (u ∘ t) from dv,↓reduceIte]
    exact (mul_comm _ _).le
  · intro e he
    apply mul_nonneg (nonneg _ he)
    apply prod_nonneg
    intro i _
    split
    · exact positive _
    exact le_rfl

theorem first_moment (u a : ι → ℕ) (c : ι → ℝ) (positive : ∀ i, 0 ≤ c i)
    {S : Finset ℕ} {K : ℕ → ℝ} (cap : P.ClassBound k z S K) (mem : ∀ i, u i ∈ S) :
    P.integral k (classLoad z u a c) ≤ ∑ i, c i * K (u i) := by
  unfold integral classLoad
  simp only [mul_sum,expect_sum_comm]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap _ (mem i) (a i)) (positive i))
  unfold integral
  rw [mul_expect]
  exact le_of_eq (expect_congr rfl fun x _ => mul_left_comm _ _ _)

end ErdosStraus.Joint.Sequential.Process
