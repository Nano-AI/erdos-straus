module

public import ErdosStraus.JointProcess
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An independent refresh of coordinates, as a density relative to the
uniform product measure. The density estimate only bounds the cost on
the support of the restricted measure. -/
public section
noncomputable section
namespace ErdosStraus.Joint.Sequential
open Finset
open scoped Classical BigOperators

variable {n : ℕ} {D : Fin n → Type} [∀ i, Fintype (D i)]

/-- Keep x with probability q, otherwise use a uniform element. -/
@[expose] def retain {V : Type} [Fintype V] (q : ℝ) (x y : V) : ℝ :=
  (1-q) + q*(if x = y then (Fintype.card V : ℝ) else 0)

theorem retain_nonneg {V : Type} [Fintype V] {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1)
    (x y : V) : 0 ≤ retain q x y := by
  unfold retain
  have := sub_nonneg.mpr hi
  split <;> positivity

theorem retain_avg {V : Type} [Fintype V] [Nonempty V] (q : ℝ) (x : V) (f : V → ℝ) :
    (𝔼 y, retain q x y * f y) = (1-q)*(𝔼 y, f y) + q*f x := by
  simp only [retain,add_mul,mul_assoc,expect_add_distrib,←mul_expect,expect_boole_mul]

@[expose] def kernel (q : Fin n → ℝ) (x y : Point D) : ℝ :=
  ∏ i, retain (q i) (x i) (y i)

theorem kernel_symm (q : Fin n → ℝ) (x y : Point D) : kernel q x y = kernel q y x := by
  apply prod_congr rfl
  intro i _
  rw [retain,retain,show x i = y i ↔ y i = x i from eq_comm]

theorem kernel_nonneg {q : Fin n → ℝ} (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1)
    (x y : Point D) : 0 ≤ kernel q x y :=
  prod_nonneg fun i _ => retain_nonneg (lo i) (hi i) _ _

@[expose] def refresh (q : Fin n → ℝ) (f : Point D → ℝ) (x : Point D) : ℝ :=
  𝔼 y, kernel q x y * f y

theorem refresh_swap (q : Fin n → ℝ) (f g : Point D → ℝ) :
    (𝔼 x, f x * refresh q g x) = 𝔼 x, refresh q f x * g x := by
  simp only [refresh,mul_expect,expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by
    rw [kernel_symm q y x]; ring

/-- The product coordinates can have different cardinalities. -/
theorem expect_factored (f : ∀ i, D i → ℝ) :
    (𝔼 x : Point D, ∏ i, f i (x i)) = ∏ i, 𝔼 v, f i v := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    Fintype.card_pi,Nat.cast_prod,Point]

variable [∀ i, Nonempty (D i)]

theorem refresh_factored (q : Fin n → ℝ) (f : ∀ i, D i → ℝ) (x : Point D) :
    refresh q (fun y => ∏ i, f i (y i)) x =
    ∏ i, ((1-q i)*(𝔼 v, f i v)+q i*f i (x i)) := by
  simp only [refresh,kernel,←prod_mul_distrib]
  rw [expect_factored (fun i v => retain (q i) (x i) v * f i v)]
  simp only [retain_avg]

/-- Integrate normalized transition factors from the last coordinate
backwards, keeping track of discarded mass. -/
theorem prefix_bound (g : Fin n → Point D → ℝ)
    (nonneg : ∀ i x, 0 ≤ g i x) (known : ∀ i, Before (i.val+1) (g i))
    (bound : ∀ i x, average i (g i) x ≤ 1) :
    (𝔼 x, ∏ i, g i x) ≤ 1 := by
  let a (k : ℕ) (x : Point D) := ∏ i ∈ Process.stages n k, g i x
  have early (k : ℕ) : Before k (a k) := by
    intro j hj x v
    apply prod_congr rfl
    intro i hi
    have lt := (mem_filter.mp hi).2
    exact known i j (by omega) x v
  suffices all : ∀ k : ℕ, k ≤ n → (𝔼 x, a k x) ≤ 1 by
    simpa [a] using all n le_rfl
  intro k hk
  induction k with
  | zero => simp [a]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have step : a (k+1) = fun x => a k x * g i x := by
      funext x
      unfold a
      rw [Process.stages_step i,prod_insert (Process.outside i),mul_comm]
    rw [step,expect_pull i (early k)]
    refine le_trans ?_ (ih (by omega))
    apply expect_le_expect
    intro x _
    exact mul_le_of_le_one_right (prod_nonneg fun j _ => nonneg j x) (bound i x)

namespace Process
variable (P : Process D)

/-- The cost of a path is weighted by the probabilities of retaining
the coordinates. A coordinate with weight zero contributes nothing. -/
@[expose] def weighted (q : Fin n → ℝ) (y : Point D) : ℝ :=
  ∑ i, q i * P.load i y

private theorem normalized {q : Fin n → ℝ} (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1)
    (x : Point D) :
    (𝔼 y, kernel q x y * P.weight n y / Real.exp (2*P.weighted q y)) ≤ 1 := by
  let g (i : Fin n) (y : Point D) :=
    retain (q i) (x i) (y i) * P.factor i y / Real.exp (2*(q i * P.load i y))
  simp only [weight,stages_all,kernel,weighted,mul_sum,Real.exp_sum,
    ←prod_mul_distrib,←prod_div_distrib]
  apply prefix_bound g
  · exact fun i y => div_nonneg (mul_nonneg (retain_nonneg (lo i) (hi i) _ _)
      (P.factor_nonneg i y)) (Real.exp_pos _).le
  · intro i j hj y v
    have h : i ≠ j := by intro e; subst j; omega
    unfold g
    rw [Function.update_of_ne h,P.before_factor i j hj,P.known i j (by omega)]
  · intro i y
    unfold average g
    simp only [P.known i i le_rfl,Function.update_self,←expect_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [one_mul,retain_avg (q i) (x i) (fun v => P.factor i (Function.update y i v))]
    have k : (𝔼 v, P.factor i (Function.update y i v)) ≤ 1 := by
      change average i (P.factor i) y ≤ 1
      rw [P.average_factor]
      exact (flag_bounds _).2
    have b := P.factor_le i (Function.update y i (x i))
    rw [P.known i i le_rfl] at b
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (hi i)))
      (mul_le_mul_of_nonneg_left b (lo i))) ?_
    exact le_trans (by apply le_of_eq; ring) (Real.add_one_le_exp _)

/-- The density can be restricted to any set of paths, for example one
character sign. We only bound the cost where the density is positive. -/
theorem refresh_bound {q : Fin n → ℝ} (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1)
    {A : Point D → ℝ} {c t : ℝ} (nn : 0 ≤ c)
    (dom : ∀ y, A y ≤ c * P.weight n y)
    (budget : ∀ y, 0 < A y → P.weighted q y ≤ t)
    (x : Point D) : refresh q A x ≤ c * Real.exp (2*t) := by
  let f (y : Point D) := kernel q x y * P.weight n y / Real.exp (2*P.weighted q y)
  have b : (𝔼 y, f y) ≤ 1 := P.normalized lo hi x
  have ct : 0 ≤ c * Real.exp (2*t) := by positivity
  refine le_trans ?_ (mul_le_of_le_one_right ct b)
  unfold refresh
  rw [mul_expect]
  apply expect_le_expect
  intro y _
  have ky := kernel_nonneg lo hi x y
  have wy := P.weight_nonneg n y
  by_cases pos : 0 < A y
  · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (budget y pos)
      (by norm_num : (0:ℝ) ≤ 2))
    have fy : 0 ≤ f y := div_nonneg (mul_nonneg ky wy) (Real.exp_pos _).le
    calc
      _ ≤ kernel q x y * (c * P.weight n y) := mul_le_mul_of_nonneg_left (dom y) ky
      _ = c * Real.exp (2*P.weighted q y) * f y := by
        unfold f
        rw [mul_assoc c,mul_div_cancel₀ _ (Real.exp_pos _).ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he nn) fy
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ky (le_of_not_gt pos))
      (mul_nonneg ct (div_nonneg (mul_nonneg ky wy) (Real.exp_pos _).le))

end Process
end ErdosStraus.Joint.Sequential
