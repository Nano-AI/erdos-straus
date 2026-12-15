module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The determinant surface in the Type I upper sieve. We count the points
and the points where a given linear form vanishes over an odd finite
field. The orbit and the distribution of integral points are separate.
-/
public section
namespace ErdosStraus.Mean

variable {F : Type*} [Field F] {d l : F}

/-- Coordinates are (n,e,f). -/
abbrev Surface (d : F) := {t : F × F × F // t.2.1*t.2.2 = 1+d*t.1^2}

abbrev Cut (d l : F) := {t : F × F × F //
  t.2.1*t.2.2 = 1+d*t.1^2 ∧ t.2.2 = l*t.1}

private theorem root_iff (hd : d ≠ 0) (n : F) :
    (d*n)^2 = -d ↔ 0 = 1+d*n^2 := by
  constructor
  · intro h; apply mul_left_cancel₀ hd; linear_combination -h
  · intro h; linear_combination -d * h

/-- The two summands are f nonzero and f zero respectively.
In the latter the square root is d*n and the free coordinate is e. -/
noncomputable def surfaceEquiv (hd : d ≠ 0) :
    (F × Fˣ) ⊕ ({z : F // z^2 = -d} × F) ≃ Surface d := by
  classical
  refine {
    toFun := fun t => Sum.elim
      (fun nf => ⟨(nf.1, (1+d*nf.1^2)/(nf.2 : F), (nf.2 : F)),
        div_mul_cancel₀ _ nf.2.ne_zero⟩)
      (fun ze => ⟨(ze.1.val/d,ze.2,0),by
        change ze.2*0 = 1+d*(ze.1.val/d)^2
        rw [mul_zero,←root_iff hd,mul_div_cancel₀ _ hd]
        exact ze.1.property⟩) t
    invFun := fun t =>
      if h : t.val.2.2 = 0 then
        Sum.inr (⟨d*t.val.1, (root_iff hd _).mpr (by
          have a := t.property
          rwa [h,mul_zero] at a)⟩, t.val.2.1)
      else Sum.inl (t.val.1, Units.mk0 t.val.2.2 h)
    left_inv := ?_
    right_inv := ?_ }
  · rintro (⟨n,f⟩ | ⟨z,e⟩)
    · simp [f.ne_zero]
    · simp [mul_div_cancel₀ _ hd]
  · rintro ⟨⟨n,e,f⟩,h⟩
    change e*f = 1+d*n^2 at h
    by_cases hf : f = 0
    · subst f
      simp [mul_div_cancel_left₀ _ hd]
    · simp [hf,←h,mul_div_cancel_right₀ _ hf]

/-- On the section f=l*n, a nonzero slope forces n to be nonzero.
Every nonzero n occurs once. -/
noncomputable def cutEquiv (d : F) (hl : l ≠ 0) : Fˣ ≃ Cut d l where
  toFun n := ⟨((n : F), (1+d*(n : F)^2)/(l*n), l*n),
    div_mul_cancel₀ _ (mul_ne_zero hl n.ne_zero),rfl⟩
  invFun t := Units.mk0 t.val.1 (by
    intro z
    have h := t.property.1
    rw [t.property.2,z] at h
    simp at h)
  left_inv _ := Units.ext rfl
  right_inv := by
    rintro ⟨⟨n,e,f⟩,h,z⟩
    change e*f = 1+d*n^2 at h
    change f = l*n at z
    subst f
    have hn : n ≠ 0 := by intro h0; simp [h0] at h
    simp [←h,mul_div_cancel_right₀ _ (mul_ne_zero hl hn)]

variable [Fintype F] [DecidableEq F]

theorem surface_count (hd : d ≠ 0) (odd : ringChar F ≠ 2) :
    (Fintype.card (Surface d) : ℤ) =
      Fintype.card F * ((Fintype.card F : ℤ) + quadraticChar F (-d)) := by
  have r := quadraticChar_card_sqrts odd (-d)
  rw [Set.toFinset_card] at r
  have one : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [← Fintype.card_congr (surfaceEquiv hd),Fintype.card_sum,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_units]
  push_cast [Nat.cast_sub one]
  have hr : (Fintype.card {z : F // z^2 = -d} : ℤ) = quadraticChar F (-d) + 1 := r
  rw [hr]; ring

theorem cut_count (d : F) (hl : l ≠ 0) :
    Fintype.card (Cut d l) = Fintype.card F - 1 := by
  rw [← Fintype.card_congr (cutEquiv d hl),Fintype.card_units]

end ErdosStraus.Mean
