module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Rigidity at a large prime shared with an earlier search modulus.
The new residue is −A/C. For a split it is reduced with A,C > 1.
For a product it has C = 1 and A odd. The arithmetic uses no bounds
on the sizes of the old divisors individually.
-/
public section
namespace ErdosStraus.Window
variable {A C r u j k : ℕ}

/-- A numerical separation condition for a test with cofactor u. -/
@[expose] def Large (r A C u : ℕ) := (A+C)*(4*A*C*u^2) < r

structure Ratio (A C : ℕ) : Prop where
  num : 1 < A
  den : 0 < C
  reduced : A.Coprime C
  odd : C = 1 → A % 2 = 1

theorem Large.mono {v : ℕ} (h : Large r A C u) (le : v ≤ u) :
    Large r A C v :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left le 2))) h

theorem Large.bounds (h : Large r A C u) (rat : Ratio A C) (hu : 0 < u) :
    4*A*C*u^2 < r ∧ A < r ∧ C < r := by
  have ha := rat.num
  have hc := rat.den
  have b : 0 < 4*A*C*u^2 := by positivity
  have e := (Nat.le_mul_of_pos_right (A+C) b).trans_lt h
  exact ⟨(Nat.le_mul_of_pos_left _ (by omega : 0 < A+C)).trans_lt h,by omega,by omega⟩

private theorem linear_small (gap : Large r A C u) (hj : 0 < j) (hk : 0 < k)
    (bound : j*k ≤ 4*A*C*u^2) : A*k+C*j < r := by
  have h₁ := (Nat.le_mul_of_pos_right j hk).trans bound
  have h₂ := (Nat.le_mul_of_pos_left k hj).trans bound
  apply lt_of_le_of_lt _ gap
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ h₁)

/-- Lift a congruence against a small residue without signed remainders. -/
theorem lift_residue {x a : ℕ} (lt : a < r) (eq : x ≡ a [MOD r]) :
    ∃ j, x = a+j*r := by
  exact ⟨x/r,by
    have h := Nat.mod_add_div x r
    rw [show x%r = a from Eq.trans eq (Nat.mod_eq_of_lt lt),mul_comm r] at h
    exact h.symm⟩

private theorem exact_midpoint {x y b : ℕ} (sum : x+y = 2*b) (mul : x*y = b*b) :
    x = b ∧ y = b := by
  have eq : ((x:ℤ)-b)^2 = 0 := by
    have h : (x:ℤ)+y = 2*b := by exact_mod_cast sum
    have g : (x:ℤ)*y = (b:ℤ)*b := by exact_mod_cast mul
    nlinarith [congrArg (fun z : ℤ => (x:ℤ)*z) h]
  have : (x:ℤ)-b = 0 := sq_eq_zero_iff.mp eq
  omega

private theorem split_identity (rat : Ratio A C) (hu : 0 < u) (gap : Large r A C u)
    (hj : 0 < j) (hk : 0 < k)
    (h : A*k+C*j+r*(j*k) = A*C*(2*u+r*u^2)) :
    A*k = A*C*u ∧ C*j = A*C*u := by
  have ha := rat.num
  have hc := rat.den
  have hr : 0 < r := Nat.zero_lt_of_lt (gap.bounds rat hu).2.1
  have bound : 2*u ≤ 3*r*u^2 := by
    have hi : u ≤ r*u^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) u).trans
      (Nat.le_mul_of_pos_left _ hr)
    nlinarith only [hi]
  have jk : j*k ≤ 4*A*C*u^2 := by
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      _ ≤ A*k+C*j+r*(j*k) := Nat.le_add_left _ _
      _ = _ := h
      _ ≤ A*C*(3*r*u^2+r*u^2) := Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)
      _ = _ := by ring
  have small := linear_small gap hj hk jk
  have small' : 2*(A*C*u) < r := by
    refine lt_of_le_of_lt ?_ (gap.bounds rat hu).1
    have su : u ≤ u^2 := Nat.le_self_pow (by decide : 2 ≠ 0) u
    calc
      _ = 2*A*C*u := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right C (Nat.mul_le_mul_right A
        (by decide : 2 ≤ 4))) su
  have s : A*k+C*j = 2*(A*C*u) := by
    have eq : A*k+C*j+r*(j*k) = 2*(A*C*u)+r*(A*C*u^2) := by rw [h]; ring
    have e : A*k+C*j ≡ 2*(A*C*u) [MOD r] := by
      apply (Nat.modEq_add_modulus_mul_iff (c := A*C*u^2)).mp
      rw [← eq]
      exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)
    exact e.eq_of_lt_of_lt small small'
  have p : j*k = A*C*u^2 := by
    apply Nat.eq_of_mul_eq_mul_left hr
    apply Nat.add_left_cancel (n := 2*(A*C*u))
    calc
      _ = A*k+C*j+r*(j*k) := by rw [s]
      _ = _ := h
      _ = _ := by ring
  exact exact_midpoint s (by
    calc
      _ = A*C*(j*k) := by ring
      _ = _ := by rw [p]; ring)

/-- Any earlier split sharing the large prime must use the exact same
rational parameter e/s = A/C. In particular AC divides its index. -/
theorem split_rigidity {e f s : ℕ}
    (rat : Ratio A C) (hu : 0 < u) (gap : Large r A C u)
    (eq : 4*s = r*u+1) (prod : e*f = s^2)
    (collision : 4*C*e ≡ A [MOD r]) :
    C*e = A*s ∧ A*f = C*s ∧ A*C ∣ s := by
  have ha := rat.num
  have hc := rat.den
  obtain ⟨_,ar,cr⟩ := gap.bounds rat hu
  have hr : 0 < r := by omega
  have second : 4*A*f ≡ C [MOD r] := by
    calc
      _ = A*(4*f) := by ring
      _ ≡ 4*C*e*(4*f) [MOD r] := collision.symm.mul_right _
      _ = C + r*(C*u*(r*u+2)) := by
        calc
          _ = C*(4*s)^2 := by rw [mul_pow,← prod]; ring
          _ = _ := by rw [eq]; ring
      _ ≡ C [MOD r] := (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  obtain ⟨j,hex⟩ := lift_residue ar collision
  obtain ⟨k,hfx⟩ := lift_residue cr second
  have hj : 0 < j := by
    by_contra! j0
    have ca : C ∣ A := ⟨4*e,by nlinarith [show j=0 by omega]⟩
    have c1 := rat.reduced.symm.eq_one_of_dvd ca
    rw [c1,show j=0 by omega] at hex
    have := rat.odd c1
    omega
  have hk : 0 < k := by
    by_contra! k0
    have ac : A ∣ C := ⟨4*f,by nlinarith [show k=0 by omega]⟩
    have := rat.reduced.eq_one_of_dvd ac
    omega
  have identities : A*k+C*j+r*(j*k) = A*C*(2*u+r*u^2) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    apply Nat.add_left_cancel (n := A*C)
    calc
      _ = (A+j*r)*(C+k*r) := by ring
      _ = A*C*(4*s)^2 := by rw [← hex,← hfx,mul_pow,← prod]; ring
      _ = _ := by rw [eq]; ring
  obtain ⟨ak,cj⟩ := split_identity rat hu gap hj hk identities
  have kk : k = C*u := Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) (by rw [ak,mul_assoc])
  have jj : j = A*u := Nat.eq_of_mul_eq_mul_left hc (by rw [cj]; ring)
  have e₁ : C*e = A*s := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      _ = A+j*r := by rw [← mul_assoc,hex]
      _ = A*(4*s) := by rw [jj,eq]; ring
      _ = _ := by ring
  have e₂ : A*f = C*s := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      _ = C+k*r := by rw [← mul_assoc,hfx]
      _ = C*(4*s) := by rw [kk,eq]; ring
      _ = _ := by ring
  exact ⟨e₁,e₂,rat.reduced.mul_dvd_of_dvd_of_dvd
    (rat.reduced.dvd_of_dvd_mul_left ⟨f,e₂.symm⟩)
    (rat.reduced.symm.dvd_of_dvd_mul_left ⟨e,e₁.symm⟩)⟩


/-- Every D dividing r·u either divides u or can be written r·d with d dividing u. -/
theorem divisor_cases {D : ℕ} (pr : Nat.Prime r) (div : D ∣ r*u) :
    D ∣ u ∨ ∃ d, D = r*d ∧ d ∣ u := by
  by_cases h : r ∣ D
  · obtain ⟨d,rfl⟩ := h
    exact .inr ⟨d,rfl,(Nat.mul_dvd_mul_iff_left pr.pos).mp div⟩
  exact .inl ((pr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left div)

private theorem product_identity {D : ℕ} (pr : Nat.Prime r) (rat : Ratio A C)
    (hu : 0 < u) (gap : Large r A C u) (div : D ∣ r*u)
    (hk : 0 < k) (h : A*k+C*j+r*(j*k) = 4*A*C*u*D) : j = 0 := by
  have ha := rat.num
  have hc := rat.den
  by_contra! hne
  have hj := Nat.pos_of_ne_zero hne
  have hpos : 0 < A*k+C*j := by positivity
  have low : r ≤ r*(j*k) := Nat.le_mul_of_pos_right r (by positivity)
  rcases divisor_cases pr div with dv | ⟨d,rfl,dv⟩
  · have lt : 4*A*C*u*D < r := by
      refine lt_of_le_of_lt ?_ (gap.bounds rat hu).1
      rw [mul_assoc (4*A*C),pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hu dv))
    omega
  · have eq : A*k+C*j+r*(j*k) = r*(4*A*C*u*d) := by rw [h]; ring
    have jk : j*k ≤ 4*A*C*u^2 := by
      have b := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_left _ _) eq.le) pr.pos
      refine b.trans ?_
      rw [mul_assoc (4*A*C),pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hu dv))
    have dv' : r ∣ A*k+C*j :=
      (Nat.dvd_add_iff_left (dvd_mul_right r (j*k))).mpr ⟨_,eq⟩
    exact (linear_small gap hj hk jk).not_ge (Nat.le_of_dvd hpos dv')

/-- An earlier product class meeting the proposed residue must be
the identical integral shift. Nonintegral reduced ratios cannot occur. -/
theorem product_rigidity {D w v : ℕ} (pr : Nat.Prime r) (rat : Ratio A C)
    (hu : 0 < u) (gap : Large r A C u) (div : D ∣ r*u)
    (prod : w*v = 4*(r*u)*D+1) (collision : C*w ≡ A [MOD r]) :
    C = 1 ∧ w = A := by
  have ha := rat.num
  have hc := rat.den
  obtain ⟨_,ar,cr⟩ := gap.bounds rat hu
  have second : A*v ≡ C [MOD r] := by
    calc
      _ ≡ C*w*v [MOD r] := collision.symm.mul_right _
      _ = C + r*(4*C*u*D) := by rw [mul_assoc,prod]; ring
      _ ≡ C [MOD r] := (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  obtain ⟨j,hw⟩ := lift_residue ar collision
  obtain ⟨k,hv⟩ := lift_residue cr second
  have hk : 0 < k := by
    by_contra! k0
    rw [show k = 0 by omega,zero_mul,add_zero] at hv
    have := rat.reduced.eq_one_of_dvd ⟨v,hv.symm⟩
    omega
  have identities : A*k+C*j+r*(j*k) = 4*A*C*u*D := by
    apply Nat.eq_of_mul_eq_mul_left pr.pos
    apply Nat.add_left_cancel (n := A*C)
    calc
      _ = (A+j*r)*(C+k*r) := by ring
      _ = C*A*(w*v) := by rw [←hw,←hv]; ring
      _ = _ := by rw [prod]; ring
  rw [product_identity pr rat hu gap div hk identities,zero_mul,add_zero] at hw
  have c1 := rat.reduced.symm.eq_one_of_dvd ⟨w,hw.symm⟩
  exact ⟨c1,by rwa [c1,one_mul] at hw⟩

end ErdosStraus.Window
