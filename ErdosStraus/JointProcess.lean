module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite sequential construction for the lower bound in the joint search.
The coordinates may have different sizes. A step is discarded if its
predicted loss is too large. Otherwise it is uniform on the allowed values.
The weight is the density of the surviving paths relative to product measure.
-/
public section
noncomputable section
namespace ErdosStraus.Joint.Sequential
open Finset
open scoped Classical BigOperators

variable {n : ℕ} {D : Fin n → Type}

abbrev Point (D : Fin n → Type) := ∀ i, D i

/-- Only coordinates numbered strictly below k can affect f. -/
@[expose] def Before {α : Type} (k : ℕ) (f : Point D → α) : Prop :=
  ∀ j : Fin n, k ≤ j.val → ∀ x v, f (Function.update x j v) = f x

theorem Before.mono {α : Type} {k l : ℕ} {f : Point D → α}
    (h : Before k f) (le : k ≤ l) : Before l f :=
  fun j hj => h j (le.trans hj)

@[expose] def flag (a : Prop) : ℝ := if a then 1 else 0

theorem flag_bounds (a : Prop) : 0 ≤ flag a ∧ flag a ≤ 1 := by
  unfold flag
  split <;> simp

variable [∀ i, Fintype (D i)]

@[expose] def average (i : Fin n) (f : Point D → ℝ) (x : Point D) : ℝ :=
  𝔼 v : D i, f (Function.update x i v)

theorem before_average {i : Fin n} {f : Point D → ℝ} (h : Before (i.val+1) f) :
    Before i.val (average i f) := by
  intro j hj x v
  unfold average
  apply expect_congr rfl
  intro w _
  by_cases e : j = i
  · subst j
    rw [Function.update_idem]
  rw [Function.update_comm e,h j (by omega)]

theorem average_mul (i : Fin n) {f : Point D → ℝ} (h : Before i.val f)
    (g : Point D → ℝ) (x : Point D) :
    average i (fun y => f y * g y) x = f x * average i g x := by
  unfold average
  rw [mul_expect]
  exact expect_congr rfl fun v _ => by simp only [h i le_rfl]

private theorem expect_product {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 a : A, 𝔼 b : B, f (a,b)) = 𝔼 y, f y := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,← sum_div,div_div,mul_comm (Fintype.card B : ℝ)]

section
variable [∀ i, Nonempty (D i)]

/-- Exchanging a coordinate with an independent copy preserves uniform measure. -/
theorem expect_average (i : Fin n) (f : Point D → ℝ) :
    (𝔼 x, average i f x) = 𝔼 x, f x := by
  let swap : Point D × D i → Point D × D i := fun y =>
    (Function.update y.1 i y.2,y.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨x,v⟩
    simp only [swap,Function.update_idem,Function.update_eq_self,Function.update_self]
  have e := Fintype.expect_bijective swap inv.bijective
    (fun y => f (Function.update y.1 i y.2)) (fun y => f y.1) (fun _ => rfl)
  rw [← expect_product,← expect_product] at e
  simpa only [average,Fintype.expect_const] using e

theorem expect_pull (i : Fin n) {f : Point D → ℝ} (h : Before i.val f)
    (g : Point D → ℝ) :
    (𝔼 x, f x * g x) = 𝔼 x, f x * average i g x := by
  rw [← expect_average i (fun x => f x * g x)]
  exact expect_congr rfl fun x _ => average_mul i h g x

end

/-- The one-step lower bound is typically supplied by a union bound. -/
structure Process (D : Fin n → Type) [∀ i, Fintype (D i)] where
  threshold : Fin n → ℝ
  positive : ∀ i, 0 < threshold i
  small : ∀ i, threshold i ≤ 1/4
  load : Fin n → Point D → ℝ
  nonneg : ∀ i x, 0 ≤ load i x
  known : ∀ i, Before i.val (load i)
  allowed : Fin n → Point D → Prop
  decided : ∀ i, Before (i.val+1) (allowed i)
  retains : ∀ i x, 1 - load i x ≤ average i (fun y => flag (allowed i y)) x

namespace Process
variable (P : Process D)

@[expose] def keep (i : Fin n) := average i fun x => flag (P.allowed i x)

theorem before_keep (i : Fin n) : Before i.val (P.keep i) := by
  apply before_average
  intro j hj x v
  exact congrArg flag (P.decided i j hj x v)

@[expose] def factor (i : Fin n) (x : Point D) : ℝ :=
  if P.load i x ≤ P.threshold i then flag (P.allowed i x) / P.keep i x else 0

theorem before_factor (i : Fin n) : Before (i.val+1) (P.factor i) := by
  intro j hj x v
  have ij : i.val ≤ j.val := by omega
  unfold factor
  rw [P.known i j ij, P.decided i j hj, P.before_keep i j ij]

theorem keep_pos {i : Fin n} {x : Point D} (h : P.load i x ≤ P.threshold i) :
    0 < P.keep i x := by
  exact lt_of_lt_of_le (by linarith [P.small i] : 0 < 1-P.load i x) (P.retains i x)

theorem factor_nonneg (i : Fin n) (x : Point D) : 0 ≤ P.factor i x := by
  unfold factor
  split
  · rename_i h
    exact div_nonneg (flag_bounds _).1 (P.keep_pos h).le
  · exact le_rfl

theorem factor_le (i : Fin n) (x : Point D) :
    P.factor i x ≤ 1 + 2*P.load i x := by
  have nn := P.nonneg i x
  unfold factor
  split
  · rename_i h
    apply (div_le_iff₀ (P.keep_pos h)).mpr
    have ret : 1 - P.load i x ≤ P.keep i x := P.retains i x
    have bound : P.load i x ≤ 1/2 := by linarith [P.small i]
    refine (flag_bounds _).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ret (by positivity)))
    nlinarith [mul_nonneg nn (sub_nonneg.mpr bound)]
  · positivity

theorem factor_bound (i : Fin n) (x : Point D) :
    P.factor i x ≤ 1 + 2*P.threshold i := by
  by_cases h : P.load i x ≤ P.threshold i
  · exact (P.factor_le i x).trans (by linarith)
  · rw [factor, ite_eq_right h]
    linarith [P.positive i]

theorem average_factor [∀ j, Nonempty (D j)] (i : Fin n) (x : Point D) :
    average i (P.factor i) x = flag (P.load i x ≤ P.threshold i) := by
  unfold average factor
  simp only [P.known i i le_rfl,P.before_keep i i le_rfl]
  by_cases h : P.load i x ≤ P.threshold i
  · simp only [h,↓reduceIte,← expect_div]
    exact (div_self (P.keep_pos h).ne').trans (by simp [flag])
  · simp [flag,h]

/-- Prefix of the coordinates already exposed. -/
@[expose] def stages (n k : ℕ) := univ.filter fun i : Fin n => i.val < k

theorem stages_step (i : Fin n) : stages n (i.val+1) = insert i (stages n i.val) := by
  ext j
  simp [stages]
  omega

theorem outside (i : Fin n) : i ∉ stages n i.val := by simp [stages]

@[simp] theorem stages_empty (n : ℕ) : stages n 0 = ∅ := by simp [stages]
@[simp] theorem stages_all (n : ℕ) : stages n n = univ := by
  ext i
  simp [stages]

@[expose] def weight (k : ℕ) (x : Point D) := ∏ i ∈ stages n k, P.factor i x

@[simp] theorem weight_zero (x : Point D) : P.weight 0 x = 1 := by simp [weight]

theorem weight_step (i : Fin n) (x : Point D) :
    P.weight (i.val+1) x = P.weight i.val x * P.factor i x := by
  rw [weight,stages_step,prod_insert (outside i),mul_comm]
  rfl

theorem weight_nonneg (k : ℕ) (x : Point D) : 0 ≤ P.weight k x :=
  prod_nonneg fun i _ => P.factor_nonneg i x

theorem before_weight (k : ℕ) : Before k (P.weight k) := by
  intro j hj x v
  apply prod_congr rfl
  intro i hi
  have lt := (mem_filter.mp hi).2
  exact P.before_factor i j (by omega) x v

@[expose] def cost (x : Point D) := ∑ i, P.load i x

theorem weight_cost (x : Point D) : P.weight n x ≤ Real.exp (2 * P.cost x) := by
  rw [cost,mul_sum,Real.exp_sum,weight,stages_all]
  apply prod_le_prod₀ (fun i _ => P.factor_nonneg i x)
  intro i _
  apply (P.factor_le i x).trans
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem weight_vanish {x : Point D} {i : Fin n} (h : ¬ P.allowed i x) :
    P.weight n x = 0 := by
  rw [weight,stages_all]
  exact prod_eq_zero (mem_univ i) (by simp [factor,flag,h])

end Process
end ErdosStraus.Joint.Sequential
