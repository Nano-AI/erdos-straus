module

public import ErdosStraus.JointFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite transfer from character-sum estimates. The sample mass w can
be the sum of log p in each reduced class in an interval. H is the
principal term and J is the nonnegative exceptional correction. Gallagher's
analytic estimate, and the existence of suitable approximants, are inputs. -/
public section
noncomputable section
namespace ErdosStraus.Joint.Fourier
open Finset
variable {m : ℕ} [NeZero m]

@[expose] def sample (w f : UnitsMod m → ℝ) := ∑ x, w x*f x

/-- The signed error after removing the two possible main terms. -/
@[expose] def error (w σ : UnitsMod m → ℝ) (H J : ℝ) (x : UnitsMod m) :=
  w x - (H-J*σ x)/m.totient

/-- A hypothesis about the sum of absolute errors over the allowed
frequencies. It makes no reference to the event or its approximants. -/
@[expose] def ErrorBound (D : ℕ) (w σ : UnitsMod m → ℝ) (H J : ℝ) : Prop :=
  (∑ χ ∈ low m D, ‖moment (error w σ H J) χ‖) ≤ H/16

theorem mean_mono {f g : UnitsMod m → ℝ} (le : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (tot_pos m).le

theorem mean_nonneg {f : UnitsMod m → ℝ} (pos : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun x _ => pos x) (tot_pos m).le

theorem sample_mono {w f g : UnitsMod m → ℝ} (hw : ∀ x, 0 ≤ w x)
    (le : ∀ x, f x ≤ g x) : sample w f ≤ sample w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x) (hw x)

theorem mean_abs_minorant {F P : UnitsMod m → ℝ} (pos : ∀ x, 0 ≤ F x)
    (le : ∀ x, P x ≤ F x) : mean (fun x => |P x|) ≤ 2*mean F - mean P := by
  have h (x) : |P x| ≤ 2*F x - P x := by
    have := pos x
    have := le x
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (mean_mono h).trans_eq ?_
  unfold mean
  rw [sum_sub_distrib,← mul_sum]
  ring

theorem discrepancy {D : ℕ} {w σ P : UnitsMod m → ℝ} {H J : ℝ}
    (bound : ErrorBound D w σ H J) (supp : Supported D P) :
    |sample w P - (H*mean P - J*mean (fun x => σ x*P x))| ≤
      mean (fun x => |P x|)*(H/16) := by
  have e : ∑ x, error w σ H J x*P x = sample w P - (H*mean P-J*mean (fun x => σ x*P x)) := by
    unfold sample error mean
    simp only [sub_mul,div_mul_eq_mul_div,mul_assoc,sum_sub_distrib,← sum_div,← mul_sum]
    ring
  rw [← e]
  exact (sum_error supp _).trans
    (mul_le_mul_of_nonneg_left bound (mean_nonneg fun _ => abs_nonneg _))

/-- The lower transfer uses a pointwise minorant, which can be negative.
It is enough to control its mean deficit, provided the exceptional term
is absent or helps. -/
theorem transfer_lower {D : ℕ} {w σ F P : UnitsMod m → ℝ} {H J : ℝ}
    (hw : ∀ x, 0 ≤ w x) (pos : ∀ x, 0 ≤ F x) (hH : 0 ≤ H)
    (bound : ErrorBound D w σ H J) (supp : Supported D P)
    (minor : ∀ x, P x ≤ F x) (gap : mean F - mean P ≤ mean F/8)
    (sign : J * mean (fun x => σ x*P x) ≤ 0) :
    H*mean F/2 ≤ sample w F := by
  have h := (abs_le.mp (discrepancy bound supp)).1
  have norm := mul_le_mul_of_nonneg_right (mean_abs_minorant pos minor)
    (by linarith : 0 ≤ H/16)
  have main := mul_le_mul_of_nonneg_left gap hH
  have base := mul_nonneg hH (mean_nonneg pos)
  exact le_trans (by linarith) (sample_mono hw minor)

/-- On the negative sign of the exceptional character, the exceptional
main term adds to the principal one. The sign mass and mean deficit refer
only to this portion of the target. -/
theorem transfer_restricted {D : ℕ} {w σ F P : UnitsMod m → ℝ} {H J : ℝ} {η : Character m}
    (hw : ∀ x, 0 ≤ w x) (pos : ∀ x, 0 ≤ F x) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (alt : ∀ x, σ x = 1 ∨ σ x = -1) (sq : η*η = 1)
    (realSign : ∀ x : UnitsMod m, η ((x : ZMod m)⁻¹) = (σ x : ℂ))
    (cap : η.conductor ≤ D) (bound : ErrorBound (D^2) w σ H J)
    (supp : Supported D P) (minor : ∀ x, P x ≤ F x)
    (gap : mean F - mean P ≤ mean (mask σ F)/8) :
    H*mean (mask σ F)/2 ≤ sample w F := by
  have nn (x) : 0 ≤ mask σ F x := by
    unfold mask
    rcases alt x with e|e <;> rw [e] <;> linarith [pos x]
  have sub (x) : mask σ F x ≤ F x := by
    unfold mask
    rcases alt x with e|e <;> rw [e] <;> linarith [pos x]
  have lowP (x) : mask σ P x ≤ mask σ F x := by
    unfold mask
    rcases alt x with e|e <;> rw [e] <;> linarith [minor x]
  have diff : mean (mask σ F)-mean (mask σ P) ≤ mean (mask σ F)/8 := by
    apply le_trans _ gap
    have h (x) : mask σ F x-mask σ P x ≤ F x-P x := by
      unfold mask
      rcases alt x with e|e <;> rw [e] <;> linarith [minor x]
    simpa only [mean,sum_sub_distrib,sub_div] using mean_mono h
  have correction : J * mean (fun x => σ x*mask σ P x) ≤ 0 := by
    have id : (fun x => σ x*mask σ P x) = fun x => -(mask σ P x) := by
      funext x
      unfold mask
      rcases alt x with e|e <;> rw [e] <;> ring
    have mp : 0 ≤ mean (mask σ P) := by linarith [mean_nonneg nn]
    rw [id,show mean (fun x => -(mask σ P x)) = -mean (mask σ P) by
        simp only [mean,sum_neg_distrib,neg_div]]
    exact mul_nonpos_of_nonneg_of_nonpos hJ (neg_nonpos.mpr mp)
  exact (transfer_lower hw nn hH bound (supported_mask supp cap sq realSign)
    lowP diff correction).trans (sample_mono hw sub)

/-- The upper estimate does not require choosing a sign, even if the
exceptional term is as large as the principal term. -/
theorem transfer_upper {D : ℕ} {w σ F P : UnitsMod m → ℝ} {H J : ℝ}
    (hw : ∀ x, 0 ≤ w x) (pos : ∀ x, 0 ≤ F x) (hJ : 0 ≤ J) (cap : J ≤ H)
    (ge : ∀ x, -1 ≤ σ x) (bound : ErrorBound D w σ H J)
    (supp : Supported D P) (major : ∀ x, F x ≤ P x)
    (gap : mean P - mean F ≤ mean F/8) :
    sample w F ≤ 3*H*mean F := by
  have nn (x) := (pos x).trans (major x)
  have h := (abs_le.mp (discrepancy bound supp)).2
  have norm : (fun x => |P x|) = P := funext fun x => abs_of_nonneg (nn x)
  rw [norm] at h
  have h1 : -mean P ≤ mean (fun x => σ x*P x) := by
    have le (x) : -P x ≤ σ x*P x := by simpa using mul_le_mul_of_nonneg_right (ge x) (nn x)
    simpa only [mean,sum_neg_distrib,neg_div] using mean_mono le
  have h2 := mul_le_mul_of_nonneg_left h1 hJ
  have h3 := mul_le_mul_of_nonneg_right cap (mean_nonneg nn)
  have h4 := mul_le_mul_of_nonneg_left gap (hJ.trans cap)
  have h5 := mul_nonneg (hJ.trans cap) (mean_nonneg pos)
  exact (sample_mono hw major).trans (by linarith)

end ErdosStraus.Joint.Fourier
