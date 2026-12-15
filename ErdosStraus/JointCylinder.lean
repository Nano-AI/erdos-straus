module

public import ErdosStraus.JointSurvival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds for arbitrary coordinate restrictions on the exposed prefix.
Coordinates left free have bound one, regardless of how many there are. -/
public section
noncomputable section
namespace ErdosStraus.Joint.Sequential.Process
open Finset
open scoped BigOperators Classical

variable {n : ℕ} {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
variable (P : Process D) (C : ∀ i, D i → Prop)

@[expose] def cylinder (k : ℕ) (x : Point D) : ℝ :=
  ∏ i ∈ stages n k, flag (C i (x i))

omit [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] in
theorem cylinder_before (k : ℕ) : Before k (cylinder C k) := by
  intro j hj x v
  unfold cylinder
  apply prod_congr rfl
  intro i hi
  have lt := (mem_filter.mp hi).2
  have ne : i ≠ j := by omega
  simp only [Function.update_of_ne ne]

omit [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] in
theorem cylinder_nonneg (k : ℕ) (x : Point D) : 0 ≤ cylinder C k x :=
  prod_nonneg fun _ _ => (flag_bounds _).1

omit [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] in
theorem cylinder_step (i : Fin n) (x : Point D) :
    cylinder C (i.val+1) x = cylinder C i.val x * flag (C i (x i)) := by
  rw [cylinder,stages_step,prod_insert (outside i),mul_comm]
  rfl

omit [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] in
theorem cylinder_eq (k : ℕ) (x : Point D) :
    cylinder C k x = flag (∀ i : Fin n, i.val < k → C i (x i)) := by
  by_cases h : ∀ i : Fin n, i.val < k → C i (x i)
  · rw [cylinder,prod_eq_one]
    · simp [flag]; exact h
    intro i hi
    simp [flag,h i (mem_filter.mp hi).2]
  · have fail := h
    push Not at fail
    obtain ⟨i,hi,no⟩ := fail
    have mem : i ∈ stages n k := mem_filter.mpr ⟨mem_univ i,hi⟩
    rw [cylinder,prod_eq_zero mem (by simp [flag,no])]
    simp [flag,h]

/-- Use the uniform mass multiplied by the maximal change of density
at this coordinate, or just one if that is better. -/
@[expose] def cap (i : Fin n) :=
  min 1 ((1 + 2*P.threshold i) * (𝔼 v : D i, flag (C i v)))

omit [∀ i, Nonempty (D i)] in
theorem cap_nonneg (i : Fin n) : 0 ≤ P.cap C i := by
  apply le_min zero_le_one
  exact mul_nonneg (by linarith [P.positive i]) (expect_nonneg fun _ _ => (flag_bounds _).1)

theorem cap_free {i : Fin n} (free : ∀ v, C i v) : P.cap C i = 1 := by
  simp only [cap,flag,free,↓reduceIte,Fintype.expect_const,mul_one]
  exact min_eq_left (by linarith [P.positive i])

theorem average_cap (i : Fin n) (x : Point D) :
    average i (fun y => P.factor i y * flag (C i (y i))) x ≤ P.cap C i := by
  apply le_min
  · refine le_trans ?_ ((P.average_factor i x).trans_le (flag_bounds _).2)
    apply expect_le_expect
    exact fun v _ => mul_le_of_le_one_right (P.factor_nonneg _ _) (flag_bounds _).2
  · rw [mul_expect]
    unfold average
    simp only [Function.update_self]
    apply expect_le_expect
    exact fun v _ => mul_le_mul_of_nonneg_right (P.factor_bound i _) (flag_bounds _).1

theorem cylinder_integral_step (i : Fin n) :
    P.integral (i.val+1) (cylinder C (i.val+1)) ≤
      P.integral i.val (cylinder C i.val) * P.cap C i := by
  have early : Before i.val (fun x => P.weight i.val x * cylinder C i.val x) := by
    intro j hj x v
    simp only [P.before_weight i.val j hj,cylinder_before C i.val j hj]
  unfold integral
  simp only [P.weight_step,cylinder_step]
  have reord (x : Point D) : P.weight i.val x * P.factor i x *
        (cylinder C i.val x * flag (C i (x i))) =
      (P.weight i.val x * cylinder C i.val x) * (P.factor i x * flag (C i (x i))) :=
    mul_mul_mul_comm _ _ _ _
  simp only [reord]
  rw [expect_pull i early (fun x => P.factor i x * flag (C i (x i))), expect_mul]
  exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (P.average_cap C i x)
    (mul_nonneg (P.weight_nonneg _ _) (cylinder_nonneg C _ _))

theorem cylinder_bound {k : ℕ} (hk : k ≤ n) :
    P.integral k (cylinder C k) ≤ ∏ i ∈ stages n k, P.cap C i := by
  induction k with
  | zero => simp [integral,cylinder]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    refine (P.cylinder_integral_step C i).trans ?_
    change _ ≤ ∏ j ∈ stages n (i.val+1), P.cap C j
    rw [stages_step,prod_insert (outside i),mul_comm (P.cap C i)]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (P.cap_nonneg C i)

/-- A modular class restricts just the coordinates dividing its modulus.
Only these coordinates incur a loss in this product bound. -/
theorem restricted_bound {k : ℕ} (hk : k ≤ n) (S : Finset (Fin n))
    (exposed : S ⊆ stages n k) (free : ∀ i ∉ S, ∀ v, C i v) :
    P.integral k (fun x => flag (∀ i ∈ S, C i (x i))) ≤
      ∏ i ∈ S, (1 + 2*P.threshold i) * (𝔼 v : D i, flag (C i v)) := by
  have eq : (fun x : Point D => flag (∀ i ∈ S, C i (x i))) = cylinder C k := by
    funext x
    rw [cylinder_eq]
    apply congrArg flag
    apply propext
    constructor
    · intro h i _
      by_cases hi : i ∈ S
      · exact h i hi
      exact free i hi _
    · intro h i hi
      exact h i (mem_filter.mp (exposed hi)).2
  rw [eq]
  refine (P.cylinder_bound C hk).trans ?_
  rw [← prod_subset exposed (fun i _ ni => P.cap_free C (free i ni))]
  exact prod_le_prod₀ (fun i _ => P.cap_nonneg C i) (fun _ _ => min_le_right _ _)

end ErdosStraus.Joint.Sequential.Process
