module

public import ErdosStraus.JointLCM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A finite sieve of congruences. At each stage the tests consist of an
earlier congruence and a set of bad values of the current coordinate.
The two numerical budgets are exactly the inputs to be estimated by
arithmetic sums. Initial free coordinates may have empty test families.
-/
public section
noncomputable section
namespace ErdosStraus.Joint.Sequential
open Finset Process
open scoped BigOperators Classical

variable {n : ℕ} {D : Fin n → Type} {I : Fin n → Type}
variable [∀ i, Fintype (D i)] [∀ i, Fintype (I i)]

/-- The type I i indexes the retained classes whose last coordinate is i. -/
structure Sieve (D I : Fin n → Type) where
  label : Fin n → Point D → ℕ
  known : ∀ i, Before i.val (label i)
  modulus : ∀ i, I i → ℕ
  residue : ∀ i, I i → ℕ
  forbidden : ∀ i, I i → D i → Prop
  threshold : Fin n → ℝ
  positive : ∀ i, 0 < threshold i
  small : ∀ i, threshold i ≤ 1/4

namespace Sieve
variable (S : Sieve D I)

@[expose] def portion (i : Fin n) (j : I i) : ℝ :=
  𝔼 v, flag (S.forbidden i j v)

omit [∀ i, Fintype (I i)] in
theorem portion_nonneg (i : Fin n) (j : I i) : 0 ≤ S.portion i j :=
  expect_nonneg fun _ _ => (flag_bounds _).1

@[expose] def applicable (i : Fin n) (j : I i) (x : Point D) : Prop :=
  S.label i x ≡ S.residue i j [MOD S.modulus i j]

@[expose] def pass (i : Fin n) (x : Point D) : Prop :=
  ∀ j, S.applicable i j x → ¬S.forbidden i j (x i)

@[expose] def load (i : Fin n) : Point D → ℝ :=
  classLoad (S.label i) (S.modulus i) (S.residue i) (S.portion i)

variable [∀ i, Nonempty (D i)]

/-- Union bound for all compatible forbidden classes. -/
theorem one_step (i : Fin n) (x : Point D) :
    1 - S.load i x ≤ average i (fun y => flag (S.pass i y)) x := by
  let f (v : D i) (j : I i) := flag (S.forbidden i j v) * flag (S.applicable i j x)
  have nn (v) (j) : 0 ≤ f v j := mul_nonneg (flag_bounds _).1 (flag_bounds _).1
  have eq : S.load i x = 𝔼 v, ∑ j, f v j := by
    rw [expect_sum_comm]
    exact sum_congr rfl fun j _ => expect_mul univ (fun v => flag (S.forbidden i j v)) (flag (S.applicable i j x))
  rw [eq,← Fintype.expect_const (ι := D i) (1 : ℝ),← expect_sub_distrib]
  apply expect_le_expect
  intro v _
  by_cases h : S.pass i (Function.update x i v)
  · simp only [show flag (S.pass i (Function.update x i v)) = 1 by simp [flag,h]]
    exact sub_le_self _ (sum_nonneg fun j _ => nn v j)
  · have fail : ¬∀ j, S.applicable i j x → ¬ S.forbidden i j v := by
      simpa only [pass,applicable,S.known i i le_rfl,Function.update_self] using h
    push Not at fail
    obtain ⟨j,hj,bad⟩ := fail
    have one : f v j = 1 := by simp [f,flag,bad,hj]
    have all : 1 ≤ ∑ k, f v k :=
      one ▸ single_le_sum (s := univ) (f := f v) (fun k _ => nn v k) (mem_univ j)
    exact (sub_nonpos.mpr all).trans (flag_bounds _).1

@[expose] def process : Process D where
  threshold := S.threshold
  positive := S.positive
  small := S.small
  load := S.load
  nonneg i x := sum_nonneg fun j _ => mul_nonneg (S.portion_nonneg i j) (flag_bounds _).1
  known i j hj x v := by simp only [load,classLoad,S.known i j hj]
  allowed := S.pass
  decided i j hj x v := by
    have ne : i ≠ j := by omega
    simp only [pass,applicable,S.known i j (by omega : i.val ≤ j.val),Function.update_of_ne ne]
  retains := S.one_step

/-- Bounds for single classes can differ in the first and fourth
moments. For example, one may use the sharper product bound only in
the first moment, where dependence on the fixed initial cutoff is harmless. -/
structure Estimates (T : ℝ) where
  moduli : Fin n → Finset ℕ
  first : Fin n → ℕ → ℝ
  fourth : Fin n → ℕ → ℝ
  base : ∀ i j, S.modulus i j ∈ moduli i
  closed : ∀ i (t : Fin 4 → I i), univ.lcm (S.modulus i ∘ t) ∈ moduli i
  pos : ∀ i d, d ∈ moduli i → 0 ≤ fourth i d
  sharp : ∀ i, S.process.ClassBound i.val (S.label i) (moduli i) (first i)
  coarse : ∀ i, S.process.ClassBound i.val (S.label i) (moduli i) (fourth i)
  linear : (∑ i, ∑ j, S.portion i j * first i (S.modulus i j)) ≤ T/32
  quartic : (∑ i, (∑ d ∈ moduli i, fourth i d *
    (∑ j, if S.modulus i j ∣ d then S.portion i j else 0)^4) / S.threshold i ^ 4) ≤ 1/32

variable {S} {T : ℝ}

theorem Estimates.cost_bound (h : S.Estimates T) :
    ∑ i, S.process.integral i.val (S.process.load i) ≤ T/32 := by
  refine le_trans ?_ h.linear
  exact sum_le_sum fun i _ => S.process.first_moment i.val (S.label i) (S.modulus i)
    (S.residue i) (S.portion i) (S.portion_nonneg i) (h.sharp i) (h.base i)

theorem Estimates.loss_bound (h : S.Estimates T) : ∑ i, S.process.loss i ≤ 1/32 := by
  refine le_trans ?_ h.quartic
  apply sum_le_sum
  intro i _
  have eq : S.process.loss i =
      S.process.integral i.val (fun x => S.load i x ^ 4) / S.threshold i ^ 4 := by
    unfold loss integral
    rw [expect_div]
    apply expect_congr rfl
    intro x _
    dsimp only
    rw [div_pow,mul_div_assoc]
    rfl
  rw [eq]
  exact div_le_div_of_nonneg_right
    (S.process.lcm_moment i.val (S.label i) (S.modulus i) (S.residue i) (S.portion i)
      4 (S.portion_nonneg i) (h.pos i) (h.coarse i) (h.closed i)) (by positivity)

theorem Estimates.uniform (h : S.Estimates T) (tpos : 0 < T) :
    Real.exp (-(2*T))/4 ≤ 𝔼 x, flag (∀ i, S.pass i x) :=
  S.process.survival_all tpos h.loss_bound h.cost_bound

theorem Estimates.signed (h : S.Estimates T) (tpos : 0 < T)
    {bad : Point D → Prop} (i : Fin n) (small : S.threshold i ≤ 1/8)
    (early : Before (i.val+1) (fun x => flag (bad x)))
    (half : ∀ x, average i (fun y => flag (bad y)) x ≤ 1/2) :
    Real.exp (-(2*T))/4 ≤ 𝔼 x, flag ((∀ j, S.pass j x) ∧ ¬ bad x) :=
  S.process.survival_sign tpos h.loss_bound h.cost_bound i small early half

end Sieve
end ErdosStraus.Joint.Sequential
