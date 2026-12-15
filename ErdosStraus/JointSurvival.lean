module

public import ErdosStraus.JointProcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The finite change-of-measure argument. A first moment controls cost,
a fourth moment controls early termination, and a local mean bound
controls either prescribed sign even after all subsequent exclusions.
-/
public section
noncomputable section
namespace ErdosStraus.Joint.Sequential.Process
open Finset
open scoped BigOperators Classical

variable {n : ℕ} {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
variable (P : Process D)

/-- Integral against the subprobability measure before step k. -/
@[expose] def integral (k : ℕ) (f : Point D → ℝ) := 𝔼 x, P.weight k x * f x

omit [∀ i, Nonempty (D i)] in
theorem integral_nonneg (k : ℕ) {f : Point D → ℝ} (pos : ∀ x, 0 ≤ f x) :
    0 ≤ P.integral k f :=
  expect_nonneg fun x _ => mul_nonneg (P.weight_nonneg k x) (pos x)

/-- Later deletions cannot increase the integral of a nonnegative
quantity already determined by the prefix. -/
theorem step_le (i : Fin n) {f : Point D → ℝ} (pos : ∀ x, 0 ≤ f x)
    (early : Before i.val f) : P.integral (i.val+1) f ≤ P.integral i.val f := by
  have h : Before i.val (fun x => P.weight i.val x * f x) := by
    intro j hj x v
    simp only [P.before_weight i.val j hj,early j hj]
  calc
    _ = 𝔼 x, P.weight i.val x * f x * P.factor i x := by
      apply expect_congr rfl
      intro x _
      rw [P.weight_step,mul_right_comm]
    _ = 𝔼 x, P.weight i.val x * f x * average i (P.factor i) x :=
      expect_pull i h _
    _ ≤ _ := by
      apply expect_le_expect
      intro x _
      rw [P.average_factor]
      exact mul_le_of_le_one_right (mul_nonneg (P.weight_nonneg _ _) (pos x))
        (flag_bounds _).2

theorem integral_le {k l : ℕ} (kl : k ≤ l) (ln : l ≤ n)
    {f : Point D → ℝ} (pos : ∀ x, 0 ≤ f x) (early : Before k f) :
    P.integral l f ≤ P.integral k f := by
  induction l, kl using Nat.le_induction with
  | base => exact le_rfl
  | succ l kl ih =>
    exact (P.step_le ⟨l,ln⟩ pos (early.mono kl)).trans (ih (by omega))

@[expose] def mass (k : ℕ) := 𝔼 x, P.weight k x

theorem mass_le {k : ℕ} (kn : k ≤ n) : P.mass k ≤ 1 := by
  have h := P.integral_le (Nat.zero_le k) kn (f := fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ _ => rfl)
  simpa [mass,integral] using h

/-- Fourth-moment budget spent at coordinate i. -/
@[expose] def loss (i : Fin n) :=
  P.integral i.val fun x => (P.load i x / P.threshold i)^4

theorem mass_step (i : Fin n) : P.mass i.val - P.mass (i.val+1) ≤ P.loss i := by
  have step : P.mass (i.val+1) =
      𝔼 x, P.weight i.val x * flag (P.load i x ≤ P.threshold i) := by
    unfold mass
    simp only [P.weight_step]
    rw [expect_pull i (P.before_weight i.val)]
    simp only [P.average_factor]
  rw [step,mass,← expect_sub_distrib]
  apply expect_le_expect
  intro x _
  by_cases h : P.load i x ≤ P.threshold i
  · simp only [flag,h,↓reduceIte,mul_one,sub_self]
    exact mul_nonneg (P.weight_nonneg _ _) (by positivity)
  · simp only [flag,h,↓reduceIte,mul_zero,sub_zero]
    apply le_mul_of_one_le_right (P.weight_nonneg _ _)
    exact one_le_pow₀ ((one_le_div (P.positive i)).mpr (le_of_not_ge h))

theorem mass_lower : 1 - ∑ i, P.loss i ≤ P.mass n := by
  have h (k : ℕ) (hk : k ≤ n) : 1 - ∑ i ∈ stages n k, P.loss i ≤ P.mass k := by
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      change 1 - ∑ j ∈ stages n (i.val+1), P.loss j ≤ P.mass (i.val+1)
      rw [stages_step,sum_insert (outside i)]
      have prev : 1 - ∑ j ∈ stages n i.val, P.loss j ≤ P.mass i.val := ih (by omega)
      linarith only [prev,P.mass_step i]
  simpa only [stages_all] using h n le_rfl

theorem integral_cost :
    P.integral n P.cost ≤ ∑ i, P.integral i.val (P.load i) := by
  unfold integral cost
  simp only [mul_sum,expect_sum_comm]
  exact sum_le_sum fun i _ =>
    P.integral_le i.isLt.le le_rfl (P.nonneg i) (P.known i)

/-- A bad sign is known by coordinate i and occupies at most half of
that coordinate above each prefix. Its final mass is at most 5/8. -/
theorem bad_sign (i : Fin n) (small : P.threshold i ≤ 1/8)
    {g : Point D → ℝ} (pos : ∀ x, 0 ≤ g x)
    (early : Before (i.val+1) g) (half : ∀ x, average i g x ≤ 1/2) :
    P.integral n g ≤ 5/8 := by
  refine (P.integral_le i.isLt le_rfl pos early).trans ?_
  calc
    _ = 𝔼 x, P.weight i.val x * average i (fun y => P.factor i y * g y) x := by
      rw [← expect_pull i (P.before_weight i.val)]
      exact expect_congr rfl fun x _ => by simp only [P.weight_step,mul_assoc]
    _ ≤ 𝔼 x, P.weight i.val x * (5/8) := by
      apply expect_le_expect
      intro x _
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg _ _)
      calc
        _ ≤ 5/4 * average i g x := by
          unfold average
          rw [mul_expect]
          apply expect_le_expect
          intro v _
          apply mul_le_mul_of_nonneg_right _ (pos _)
          exact (P.factor_bound i _).trans (by linarith)
        _ ≤ _ := by linarith [half x]
    _ ≤ _ := by
      rw [← expect_mul]
      exact mul_le_of_le_one_left (by norm_num) (P.mass_le i.isLt.le)

@[expose] def survives (x : Point D) := ∀ i, P.allowed i x

omit [∀ i, Nonempty (D i)] in
private theorem charge {T : ℝ} (hT : 0 < T) (bad : Point D → Prop) (x : Point D) :
    P.weight n x - P.weight n x * flag (bad x) - P.weight n x * P.cost x / T ≤
      Real.exp (2*T) * flag (P.survives x ∧ ¬bad x) := by
  have nn := P.weight_nonneg n x
  have nc : 0 ≤ P.cost x := sum_nonneg fun i _ => P.nonneg i x
  have debt : 0 ≤ P.weight n x * P.cost x / T := by positivity
  by_cases h : P.survives x
  · by_cases b : bad x
    · simp only [flag,h,b,↓reduceIte,mul_one,not_true_eq_false,and_false,mul_zero]
      linarith
    simp only [flag,h,b,↓reduceIte,mul_zero,not_false_eq_true,and_self,mul_one,sub_zero]
    by_cases low : P.cost x ≤ T
    · exact (sub_le_self _ debt).trans ((P.weight_cost x).trans
        (Real.exp_le_exp.mpr (by linarith)))
    have dom : P.weight n x ≤ P.weight n x * P.cost x / T :=
      (le_div_iff₀ hT).mpr (mul_le_mul_of_nonneg_left (le_of_not_ge low) nn)
    exact (sub_nonpos.mpr dom).trans (Real.exp_pos _).le
  · obtain ⟨i,hi⟩ := not_forall.mp h
    simp [P.weight_vanish hi,flag,h]

/-- A quantitative lower bound under the *original uniform measure*,
including any sign restriction whose excluded mass is at most 5/8. -/
theorem survival {T : ℝ} (hT : 0 < T)
    (discarded : ∑ i, P.loss i ≤ 1/32)
    (budget : ∑ i, P.integral i.val (P.load i) ≤ T/32)
    {bad : Point D → Prop} (sign : P.integral n (fun x => flag (bad x)) ≤ 5/8) :
    Real.exp (-(2*T))/4 ≤ 𝔼 x, flag (P.survives x ∧ ¬bad x) := by
  have h := expect_le_expect (s := univ) (fun x _ => P.charge hT bad x)
  rw [expect_sub_distrib,expect_sub_distrib,← expect_div,← mul_expect] at h
  have c : P.integral n P.cost / T ≤ 1/32 :=
    (div_le_iff₀ hT).mpr (by linarith only [P.integral_cost,budget])
  change P.mass n - P.integral n (fun x => flag (bad x)) -
    P.integral n P.cost / T ≤ _ at h
  rw [Real.exp_neg]
  have q : (1:ℝ)/4 ≤ Real.exp (2*T) * (𝔼 x, flag (P.survives x ∧ ¬bad x)) :=
    by linarith only [P.mass_lower,discarded,sign,c,h]
  rw [← one_div,div_right_comm]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])

theorem survival_sign {T : ℝ} (hT : 0 < T)
    (discarded : ∑ j, P.loss j ≤ 1/32)
    (budget : ∑ j, P.integral j.val (P.load j) ≤ T/32)
    {bad : Point D → Prop} (i : Fin n) (small : P.threshold i ≤ 1/8)
    (early : Before (i.val+1) (fun x => flag (bad x)))
    (half : ∀ x, average i (fun y => flag (bad y)) x ≤ 1/2) :
    Real.exp (-(2*T))/4 ≤ 𝔼 x, flag (P.survives x ∧ ¬bad x) :=
  P.survival hT discarded budget (P.bad_sign i small (fun _ => (flag_bounds _).1) early half)

theorem survival_all {T : ℝ} (hT : 0 < T)
    (discarded : ∑ i, P.loss i ≤ 1/32)
    (budget : ∑ i, P.integral i.val (P.load i) ≤ T/32) :
    Real.exp (-(2*T))/4 ≤ 𝔼 x, flag (P.survives x) := by
  have h := P.survival hT discarded budget (bad := fun _ => False) (by
    simp [integral,flag]
    norm_num)
  simpa using h

end ErdosStraus.Joint.Sequential.Process
