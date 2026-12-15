module

public import ErdosStraus.JointTransfer
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Reduction to the primitive-character error sum. This is the finite
algebra of the Gallagher estimate. The estimate itself is not asserted. -/
public section
noncomputable section
namespace ErdosStraus.Joint.Fourier
open Finset
open scoped Classical
variable {m : ℕ} [NeZero m]

abbrev PrimitiveIndex := Σ d : ℕ, Character d

@[expose] def primitiveIndex (χ : Character m) : PrimitiveIndex :=
  ⟨χ.conductor,χ.primitiveCharacter⟩

omit [NeZero m] in
/-- No primitive character is counted twice at a fixed CRT modulus. -/
theorem primitive_injective : Function.Injective (primitiveIndex (m := m)) := by
  let lift (a : PrimitiveIndex) : Character m :=
    if hd : a.1 ∣ m then DirichletCharacter.changeLevel hd a.2 else 1
  have left : Function.LeftInverse lift primitiveIndex := by
    intro χ
    simp only [lift,primitiveIndex,χ.conductor_dvd_level,↓reduceDIte]
    exact χ.changeLevel_primitiveCharacter
  exact left.injective

@[expose] def primitives (D : ℕ) : Finset PrimitiveIndex :=
  (Icc 1 D).sigma (fun d => univ.filter fun ψ : Character d => ψ.IsPrimitive)

theorem primitive_sum {D : ℕ} (d : UnitsMod m → ℝ)
    (R : PrimitiveIndex → ℂ) (compat : ∀ χ : Character m, moment d χ = R (primitiveIndex χ)) :
    (∑ χ ∈ low m D, ‖moment d χ‖) ≤ ∑ a ∈ primitives D, ‖R a‖ := by
  have sub : (low m D).image primitiveIndex ⊆ primitives D := by
    intro a ha
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp ha
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,
      (mem_filter.mp hχ).2⟩,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun a => ‖R a‖) sub
    (fun a _ _ => norm_nonneg _)
  rw [sum_image primitive_injective.injOn] at h
  simpa only [compat] using h

private theorem unit_sum (χ : Character m) :
    ∑ x : UnitsMod m, χ x = if χ = 1 then (m.totient : ℂ) else 0 := by
  split
  · rename_i h
    subst χ
    simp only [MulChar.one_apply_coe,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [ZMod.card_units_eq_totient]
  · rename_i h
    have ex : ∃ a : UnitsMod m, χ a ≠ 1 := by
      by_contra! no
      exact h (MulChar.ext fun a => (no a).trans (MulChar.one_apply_coe a).symm)
    obtain ⟨a,ha⟩ := ex
    refine eq_zero_of_mul_eq_self_left ha ?_
    rw [mul_sum]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective a)
      _ _ (fun x => by rw [Units.val_mul,map_mul])

/-- An exceptional sign on units picks out exactly one character in
the transformed error, with a plus sign. -/
theorem corrected_moment {σ : UnitsMod m → ℝ} {η : Character m}
    (act : ∀ x : UnitsMod m, η x = (σ x : ℂ)) (sq : η*η = 1)
    (w : UnitsMod m → ℝ) (H J : ℝ) (χ : Character m) :
    moment (error w σ H J) χ = moment w χ - (if χ = 1 then (H : ℂ) else 0)
      + (if χ = η then (J : ℂ) else 0) := by
  have nz : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have isOne : η * χ = 1 ↔ χ = η := by
    refine ⟨fun h => ?_,fun e => e.symm ▸ sq⟩
    calc
      χ = η * (η * χ) := by rw [← mul_assoc,sq,one_mul]
      _ = η := by rw [h,mul_one]
  have val (x : UnitsMod m) :
      (error w σ H J x : ℂ)*χ x =
      (w x : ℂ)*χ x - (H : ℂ)/m.totient * χ x +
        (J : ℂ)/m.totient * (η*χ) x := by
    unfold error
    push_cast
    rw [MulChar.mul_apply,act]
    ring
  unfold moment
  simp only [val,sum_add_distrib,sum_sub_distrib,← mul_sum,unit_sum,isOne]
  split_ifs <;> simp [nz]

/-- Conductor-limited error control follows directly from the primitive
sum and the identification of the corrected prime sums. -/
theorem error_bound_of_primitive {D : ℕ} {w σ : UnitsMod m → ℝ} {H J : ℝ}
    {η : Character m} (act : ∀ x : UnitsMod m, η x = (σ x : ℂ)) (sq : η*η = 1)
    (R : PrimitiveIndex → ℂ)
    (compat : ∀ χ : Character m, moment w χ - (if χ = 1 then (H : ℂ) else 0)
      + (if χ = η then (J : ℂ) else 0) = R (primitiveIndex χ))
    (estimate : (∑ a ∈ primitives D, ‖R a‖) ≤ H/16) :
    ErrorBound D w σ H J := by
  refine (primitive_sum (error w σ H J) R ?_).trans estimate
  exact fun χ => (corrected_moment act sq w H J χ).trans (compat χ)

/-- When the exceptional coefficient is absent its correction vanishes. -/
theorem absent {σ P : UnitsMod m → ℝ} {η : Character m}
    (realSign : ∀ x : UnitsMod m, η ((x : ZMod m)⁻¹) = (σ x : ℂ))
    (zero : coeff P η = 0) : mean (fun x => σ x*P x) = 0 := by
  apply Complex.ofReal_injective
  unfold mean
  push_cast
  simpa only [coeff,realSign,mul_comm] using zero

omit [NeZero m] in
/-- A real sign character has the same values on inverse units. -/
theorem inverse_sign {σ : UnitsMod m → ℝ} {η : Character m}
    (act : ∀ x : UnitsMod m, η x = (σ x : ℂ)) (sq : η*η = 1) (x : UnitsMod m) :
    η ((x : ZMod m)⁻¹) = (σ x : ℂ) := by
  have prod : η ((x : ZMod m)⁻¹) * η x = 1 := by
    rw [← map_mul,ZMod.inv_mul_of_unit _ x.isUnit,map_one]
  have twice : η x * η x = 1 := by
    rw [← MulChar.mul_apply,sq,MulChar.one_apply_coe]
  calc
    _ = η ((x : ZMod m)⁻¹) * (η x * η x) := by rw [twice,mul_one]
    _ = _ := by rw [← mul_assoc,prod,one_mul,act]

/-- Select a sign only if the exceptional frequency actually occurs.
The lower estimate for its slice is needed only in that case. The
choice D² leaves enough conductor budget for the restriction. -/
theorem transfer_either {D : ℕ} {w σ F P : UnitsMod m → ℝ} {H J a : ℝ}
    {η : Character m} (hw : ∀ x, 0 ≤ w x) (pos : ∀ x, 0 ≤ F x)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (alt : ∀ x, σ x = 1 ∨ σ x = -1)
    (sq : η*η = 1) (act : ∀ x : UnitsMod m, η x = (σ x : ℂ))
    (bound : ErrorBound (D^2) w σ H J)
    (supp : Supported D P) (minor : ∀ x, P x ≤ F x)
    (mass : a ≤ mean F) (gap : mean F - mean P ≤ a/8)
    (slice : coeff P η ≠ 0 → a ≤ mean (mask σ F)) :
    H*a/2 ≤ sample w F := by
  have realSign := inverse_sign act sq
  by_cases h : coeff P η = 0
  · have supp' : Supported (D^2) P := by
      intro χ ne
      exact (supp _ ne).trans (Nat.le_self_pow (by decide) _)
    have sign : J * mean (fun x => σ x*P x) ≤ 0 := by
      rw [absent realSign h,mul_zero]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mass hH)
      (by norm_num : (0 : ℝ) ≤ 2)).trans
      (transfer_lower hw pos hH bound supp' minor (by linarith) sign)
  · have live := slice h
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left live hH)
      (by norm_num : (0 : ℝ) ≤ 2)).trans
      (transfer_restricted hw pos hH hJ alt sq realSign (supp _ h) bound supp minor (by linarith))

end ErdosStraus.Joint.Fourier
