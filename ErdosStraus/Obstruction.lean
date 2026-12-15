module

public import ErdosStraus.Refresh
public import ErdosStraus.Extrapolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite obstruction for tests on low-cost groups of coordinates.
The coordinates may have arbitrary cardinalities. We construct a
nonnegative density of mean one with exactly uniform small marginals.
The input is a density A supported on the survivor set, with a bound
after partial resampling.
-/
public section
noncomputable section
namespace ErdosStraus.Joint.Sequential
open Finset Extrapolate
open scoped Classical BigOperators

variable {n : ℕ} {D : Fin n → Type} [∀ i, Fintype (D i)]
  (b : Fin n → ℕ) (k : ℕ)

@[expose] def project (A : Point D → ℝ) (x : Point D) : ℝ :=
  mix k fun t => refresh (fun i => t^(b i)) A x

theorem project_swap (A f : Point D → ℝ) :
    (𝔼 x, project b k A x * f x) = 𝔼 x, A x * project b k f x := by
  simp only [project,mix,sum_mul,mul_sum,expect_sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [mul_assoc,←mul_expect,refresh_swap,mul_left_comm (A _) (coeff _ _ _)]

variable [∀ i, Nonempty (D i)]

/-- A box test is a product of arbitrary local functions on a set of
coordinates. Singletons and hence all marginal events are included. -/
theorem refresh_box (s : Finset (Fin n)) (f : ∀ i, D i → ℝ) (q : Fin n → ℝ)
    (x : Point D) :
    refresh q (fun y => ∏ i ∈ s, f i (y i)) x =
      ∏ i ∈ s, (q i * (f i (x i) - 𝔼 v, f i v) + 𝔼 v, f i v) := by
  let g (i : Fin n) (v : D i) := if i ∈ s then f i v else 1
  have expand (y : Point D) : ∏ i ∈ s, f i (y i) = ∏ i, g i (y i) := by
    simp [g]
  simp_rw [expand]
  rw [refresh_factored]
  calc
    _ = ∏ i ∈ s, ((1-q i)*(𝔼 v, g i v)+q i*g i (x i)) := by
      symm
      apply prod_subset (subset_univ _)
      intro i _ hi
      simp [g,hi]
    _ = _ := by
      apply prod_congr rfl
      intro i hi
      simp only [g,hi,↓reduceIte]
      ring

theorem project_box (s : Finset (Fin n)) (small : ∑ i ∈ s, b i ≤ k)
    (f : ∀ i, D i → ℝ) (x : Point D) :
    project b k (fun y => ∏ i ∈ s, f i (y i)) x = ∏ i ∈ s, f i (x i) := by
  unfold project
  simp_rw [refresh_box]
  rw [mix_product s (fun i => f i (x i) - 𝔼 v, f i v) (fun i => 𝔼 v, f i v) b small]
  simp

theorem project_one (x : Point D) : project b k (fun _ => 1) x = 1 := by
  simpa only [prod_empty] using
    project_box b k ∅ (by simp) (fun i (_ : D i) => (1:ℝ)) x

/-- Every product test on a low-cost set of coordinates sees the same
mean under A and its signed projection. -/
theorem project_marginal (A : Point D → ℝ) (s : Finset (Fin n))
    (small : ∑ i ∈ s, b i ≤ k) (f : ∀ i, D i → ℝ) :
    (𝔼 x, project b k A x * ∏ i ∈ s, f i (x i)) =
      𝔼 x, A x * ∏ i ∈ s, f i (x i) := by
  rw [project_swap]
  simp_rw [project_box b k s small f]

/-- The signed correction vanishes on every test fixed by projection. -/
@[expose] def law (A : Point D → ℝ) (η : ℝ) (x : Point D) : ℝ :=
  1 + η*(A x - project b k A x)

omit [∀ i, Nonempty (D i)] in
theorem law_agrees (A : Point D → ℝ) (η : ℝ) {f : Point D → ℝ}
    (fixed : ∀ x, project b k f x = f x) :
    (𝔼 x, law b k A η x * f x) = 𝔼 x, f x := by
  simp only [law,add_mul,one_mul,mul_assoc,sub_mul,expect_add_distrib,←mul_expect,
    expect_sub_distrib,project_swap,fixed,sub_self,mul_zero,add_zero]

theorem law_mean (A : Point D → ℝ) (η : ℝ) : (𝔼 x, law b k A η x) = 1 := by
  simpa using law_agrees b k A η (project_one b k (D := D))

theorem law_marginal (A : Point D → ℝ) (η : ℝ) (s : Finset (Fin n))
    (small : ∑ i ∈ s, b i ≤ k) (f : ∀ i, D i → ℝ) :
    (𝔼 x, law b k A η x * ∏ i ∈ s, f i (x i)) =
      𝔼 x : Point D, ∏ i ∈ s, f i (x i) :=
  law_agrees b k A η (project_box b k s small f)


theorem Process.project_bound (P : Process D) {A : Point D → ℝ}
    {c t : ℝ} (nn : 0 ≤ c) (pos : ∀ y, 0 ≤ A y)
    (dom : ∀ y, A y ≤ c * P.weight n y)
    (budget : ∀ y, 0 < A y → P.weighted (fun i => (1/2:ℝ)^b i) y ≤ t)
    (x : Point D) : |project b k A x| ≤ 8^k * (c * Real.exp (2*t)) := by
  apply mix_bound (by positivity)
  intro u lo hi
  have low (i : Fin n) : 0 ≤ u^b i := pow_nonneg lo _
  have high (i : Fin n) : u^b i ≤ 1 :=
    pow_le_one₀ lo (by linarith)
  have a : 0 ≤ refresh (fun i => u^b i) A x :=
    expect_nonneg fun y _ => mul_nonneg (kernel_nonneg low high x y) (pos y)
  rw [abs_of_nonneg a]
  apply P.refresh_bound low high nn dom _ x
  intro y py
  apply le_trans _ (budget y py)
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo hi _) (P.nonneg i y)

/-- An explicit law with uniform small marginals. If A has mean one and
is supported on the survivors, this law assigns them mass at least η. -/
theorem Process.law_dominates (P : Process D) {A : Point D → ℝ}
    {c t η : ℝ} (nn : 0 ≤ c) (pos : ∀ y, 0 ≤ A y)
    (dom : ∀ y, A y ≤ c * P.weight n y)
    (budget : ∀ y, 0 < A y → P.weighted (fun i => (1/2:ℝ)^b i) y ≤ t)
    (ne : 0 ≤ η) (amplitude : η * (8^k * (c * Real.exp (2*t))) ≤ 1)
    (x : Point D) : η * A x ≤ law b k A η x := by
  have h := (le_abs_self _).trans (P.project_bound b k nn pos dom budget x)
  have a := (mul_le_mul_of_nonneg_left h ne).trans amplitude
  unfold law
  linarith

omit [∀ i, Nonempty (D i)] in
/-- A nonnegative majorant that is fixed by the low-degree projection
cannot have uniform mean below η. -/
theorem majorant_floor {A f : Point D → ℝ} {η : ℝ} (pa : ∀ x, 0 ≤ A x)
    (ma : (𝔼 x, A x) = 1) (ne : 0 ≤ η)
    (dom : ∀ y, η * A y ≤ law b k A η y)
    (pf : ∀ x, 0 ≤ f x) (big : ∀ x, 0 < A x → 1 ≤ f x)
    (fixed : ∀ x, project b k f x = f x) : η ≤ 𝔼 x, f x := by
  calc
    _ = 𝔼 x, η * A x := by rw [←mul_expect,ma,mul_one]
    _ ≤ 𝔼 x, law b k A η x * f x := by
      apply expect_le_expect
      intro x _
      have p := mul_nonneg ne (pa x)
      by_cases a : 0 < A x
      · exact le_trans (le_mul_of_one_le_right p (big x a))
          (mul_le_mul_of_nonneg_right (dom x) (pf x))
      · have z := (pa x).antisymm (le_of_not_gt a)
        exact le_trans (by rw [←z,mul_zero]) (mul_nonneg (p.trans (dom x)) (pf x))
    _ = _ := law_agrees b k A η fixed

/-- A positive mass of cheap surviving paths yields a probability law
indistinguishable from uniform by *all* small-coordinate boxes. The
surviving event can additionally impose any desired exterior condition. -/
theorem Process.small_marginals (P : Process D) (E : Point D → Prop)
    {t m : ℝ} (hm : 0 < m)
    (mass : (𝔼 x, P.weight n x * flag (E x)) = m)
    (budget : ∀ x, E x → 0 < P.weight n x →
      P.weighted (fun i => (1/2:ℝ)^b i) x ≤ t) :
    ∃ ν : Point D → ℝ, (∀ x, 0 ≤ ν x) ∧ (𝔼 x, ν x) = 1 ∧
      (∀ (s : Finset (Fin n)), ∑ i ∈ s, b i ≤ k → ∀ f : ∀ i, D i → ℝ,
        (𝔼 x, ν x * ∏ i ∈ s, f i (x i)) = 𝔼 x : Point D, ∏ i ∈ s, f i (x i)) ∧
      m / (8^k * Real.exp (2*t)) ≤ 𝔼 x, ν x * flag (E x) := by
  let A (x : Point D) := (1/m) * (P.weight n x * flag (E x))
  let η := m / (8^k * Real.exp (2*t))
  have ne : 0 ≤ η := by unfold η; positivity
  have pa (x) : 0 ≤ A x := mul_nonneg (by positivity)
    (mul_nonneg (P.weight_nonneg n x) (flag_bounds _).1)
  have ma : (𝔼 x, A x) = 1 := by
    unfold A
    rw [←mul_expect,mass,one_div,inv_mul_cancel₀ hm.ne']
  have dom (x) : A x ≤ 1/m * P.weight n x := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (P.weight_nonneg n x) (flag_bounds _).2) (by positivity)
  have supp (x) (h : 0 < A x) : E x := by
    by_contra bad
    simp [A,flag,bad] at h
  have limit (x) (h : 0 < A x) : P.weighted (fun i => (1/2:ℝ)^b i) x ≤ t :=
    budget x (supp x h) (pos_of_mul_pos_right (h.trans_le (dom x)) (by positivity))
  have amp : η * (8^k * (1/m * Real.exp (2*t))) ≤ 1 := by
    apply le_of_eq
    calc
      _ = m/(8^k * Real.exp (2*t)) * (8^k * Real.exp (2*t)) * (1/m) := by unfold η; ring
      _ = _ := by rw [div_mul_cancel₀ _ (by positivity),mul_div_cancel₀ _ hm.ne']
  have cover := P.law_dominates b k (by positivity) pa dom limit ne amp
  have nn (x) : 0 ≤ law b k A η x := le_trans (mul_nonneg ne (pa x)) (cover x)
  refine ⟨law b k A η,nn,law_mean b k A η,law_marginal b k A η,?_⟩
  calc
    _ = 𝔼 x, η * A x := by rw [←mul_expect,ma,mul_one]
    _ ≤ _ := by
      apply expect_le_expect
      intro x _
      by_cases e : E x
      · simpa [flag,e] using cover x
      · simp [A,flag,e]

end ErdosStraus.Joint.Sequential
