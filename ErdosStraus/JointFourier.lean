module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourier estimates used to transfer joint avoidance from residue classes
to primes. We use the sum of the character errors and a uniform bound for
the individual Fourier coefficients. No estimate for primes is assumed
in this file. -/
public section
noncomputable section
namespace ErdosStraus.Joint.Fourier
open Finset
variable {m : ℕ} [NeZero m]

abbrev UnitsMod (m : ℕ) := (ZMod m)ˣ
abbrev Character (m : ℕ) := DirichletCharacter ℂ m

@[expose] def mean (f : UnitsMod m → ℝ) : ℝ := (∑ a, f a) / m.totient

/-- The normalized character coefficient with inverse in the argument. -/
@[expose] def coeff (f : UnitsMod m → ℝ) (χ : Character m) : ℂ :=
  (∑ a, (f a : ℂ) * χ ((a : ZMod m)⁻¹)) / m.totient

/-- The unnormalized character sum of a signed mass on the unit group. -/
@[expose] def moment (d : UnitsMod m → ℝ) (χ : Character m) : ℂ :=
  ∑ a, (d a : ℂ) * χ a

@[expose] def Supported (D : ℕ) (f : UnitsMod m → ℝ) : Prop :=
  ∀ χ : Character m, coeff f χ ≠ 0 → χ.conductor ≤ D

@[expose] def low (m D : ℕ) : Finset (Character m) :=
  univ.filter fun χ => χ.conductor ≤ D

theorem tot_pos (m : ℕ) [NeZero m] : (0 : ℝ) < m.totient :=
  Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))

theorem coeff_bound (f : UnitsMod m → ℝ) (χ : Character m) :
    ‖coeff f χ‖ ≤ mean (fun x => |f x|) := by
  unfold coeff mean
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (tot_pos m).le
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

theorem inversion (f : UnitsMod m → ℝ) (b : UnitsMod m) :
    (∑ χ : Character m, coeff f χ * χ b) = (f b : ℂ) := by
  have nz : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [coeff,div_mul_eq_mul_div,sum_mul,mul_assoc,← sum_div]
  rw [sum_comm]
  simp only [← mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _),
    Units.val_inj,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,↓reduceIte]
  exact mul_div_cancel_right₀ _ nz

/-- Summation of the errors against any function with the stated
conductor budget. Only the mean absolute value of f occurs as a loss. -/
theorem sum_error {D : ℕ} {f : UnitsMod m → ℝ} (supp : Supported D f)
    (d : UnitsMod m → ℝ) :
    |∑ x, d x*f x| ≤ mean (fun x => |f x|) * ∑ χ ∈ low m D, ‖moment d χ‖ := by
  have expand : ((∑ x, d x*f x : ℝ) : ℂ) =
      ∑ χ ∈ low m D, coeff f χ * moment d χ := by
    have full : (∑ χ ∈ low m D, coeff f χ * moment d χ) =
        ∑ χ : Character m, coeff f χ * moment d χ := by
      refine sum_subset (subset_univ _) (fun χ _ h => ?_)
      have zero : coeff f χ = 0 := by
        by_contra ne
        exact h (mem_filter.mpr ⟨mem_univ _,supp _ ne⟩)
      rw [zero,zero_mul]
    rw [full]
    simp only [moment,mul_sum]
    rw [sum_comm]
    push_cast
    apply sum_congr rfl
    intro x _
    rw [← inversion f x,mul_sum]
    exact sum_congr rfl fun χ _ => by ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,expand,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (coeff_bound _ _) (norm_nonneg _)

/-- Restrict f to the negative sign of an order-two character. -/
@[expose] def mask (σ f : UnitsMod m → ℝ) (x : UnitsMod m) := (1-σ x)/2 * f x

theorem coeff_mask {σ : UnitsMod m → ℝ} {η : Character m}
    (realSign : ∀ x : UnitsMod m, η ((x : ZMod m)⁻¹) = (σ x : ℂ))
    (f : UnitsMod m → ℝ) (χ : Character m) :
    coeff (mask σ f) χ = (coeff f χ - coeff f (χ*η))/2 := by
  unfold coeff
  rw [← sub_div,← sum_sub_distrib,div_right_comm _ (m.totient : ℂ) 2]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  simp only [mask,MulChar.mul_apply,realSign]
  push_cast
  ring

/-- Intersecting the support with the good sign at most squares the
conductor cutoff. -/
theorem supported_mask {D : ℕ} {σ f : UnitsMod m → ℝ} {η : Character m}
    (supp : Supported D f) (cap : η.conductor ≤ D) (sq : η*η = 1)
    (realSign : ∀ x : UnitsMod m, η ((x : ZMod m)⁻¹) = (σ x : ℂ)) :
    Supported (D^2) (mask σ f) := by
  intro χ nonzero
  rw [coeff_mask realSign] at nonzero
  by_cases h : coeff f χ = 0
  · have h' : coeff f (χ*η) ≠ 0 := by
      intro bad
      apply nonzero
      rw [h,bad,sub_self,zero_div]
    have dvd := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ*η) η
    rw [mul_assoc,sq,mul_one] at dvd
    rw [pow_two]
    refine (Nat.le_of_dvd ?_ (dvd_trans dvd (Nat.lcm_dvd_mul _ _))).trans
      (Nat.mul_le_mul (supp _ h') cap)
    exact Nat.mul_pos (Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _))
      (Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _))
  · rw [pow_two]
    exact (supp χ h).trans (Nat.le_mul_of_pos_left D
      ((Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero η)).trans_le cap))

end ErdosStraus.Joint.Fourier
