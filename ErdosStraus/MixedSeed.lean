module

public import ErdosStraus.MixedNormalize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A polynomial family of mixed placements. Writing a = x+2 lets us
expand all quantities as polynomials over ℕ. Their simpler defining
identities appear immediately below. In particular t is coprime to a,
so any fixed modulus can be kept out of t by choosing a multiple of it.
-/
public section
namespace ErdosStraus.Mixed.Seed
open Placement

@[expose] def a (x : ℕ) := x+2
@[expose] def L (x : ℕ) := (a x+2)^2
@[expose] def s (x : ℕ) := x^2+5*x+5
@[expose] def u (x : ℕ) := x^3+8*x^2+19*x+13
@[expose] def r (x : ℕ) := x^4+12*x^3+52*x^2+95*x+61
@[expose] def h (x : ℕ) := x^5+15*x^4+87*x^3+242*x^2+320*x+159
@[expose] def k (x : ℕ) := x^6+18*x^5+131*x^4+490*x^3+985*x^2+1000*x+399
@[expose] def t (x : ℕ) := r x*s x*u x

variable (x : ℕ)

theorem s_eq : s x+1 = a x*(a x+1) := by unfold s a; ring
theorem u_eq : u x+a x = (a x+1)*s x := by unfold u a s; ring
theorem r_eq : r x+a x+1 = (a x)^2*L x := by unfold r L a; ring
theorem h_eq : h x+1 = a x*L x*s x := by unfold h L s a; ring
theorem left_eq : r x*s x+u x = a x*h x := by unfold r s u a h; ring
theorem right_eq : r x*u x+s x = a x*k x := by unfold r u s a k; ring
theorem prod_eq : r x*u x*s x = t x := mul_right_comm _ _ _
theorem rel : h x*k x = 1+L x*t x := by unfold t r s u h k L a; ring
theorem aux_eq : s x*u x = (x+1)*r x+(a x)^2 := by unfold s u r a; ring
theorem aux_one : s x*u x = (a x)^2*(x+1)*L x+1 := by unfold s u L a; ring

theorem pa : 1 < a x := by unfold a; omega
theorem ps : a x < s x := by unfold s a; omega
theorem pu : s x < u x := by unfold s u; omega
theorem pr : u x < r x := by unfold u r; omega
theorem ph : a x < h x := by unfold a h; omega
theorem pk : a x < k x := by unfold a k; omega

theorem pt : a x < t x := by
  have s0 := (Nat.zero_lt_of_lt (pa x)).trans (ps x)
  have u0 := s0.trans (pu x)
  exact ((ps x).trans ((pu x).trans (pr x))).trans_le
    ((Nat.le_mul_of_pos_right _ s0).trans (Nat.le_mul_of_pos_right _ u0))

theorem right_larger : h x < k x := by unfold h k; omega

private theorem unit_of_add {v w : ℕ} (d : v ∣ w+1) : v.Coprime w := by
  apply Nat.coprime_of_dvd
  intro q hq qv qw
  exact hq.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right qw).mpr (dvd_trans qv d)))

theorem a_s : (a x).Coprime (s x) :=
  unit_of_add (by rw [s_eq]; exact dvd_mul_right _ _)

theorem a_su : (a x).Coprime (s x*u x) := by
  rw [aux_one]
  have c : ((a x)^2*(x+1)*L x).Coprime ((a x)^2*(x+1)*L x + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact c.of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) _) _)

theorem r_su : (r x).Coprime (s x*u x) := by
  apply Nat.coprime_of_dvd
  intro q hq qr qsu
  have qa : q ∣ (a x)^2 := by
    rw [aux_eq] at qsu
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right qr (x+1))).mpr qsu
  have both := Nat.dvd_gcd (hq.dvd_of_dvd_pow qa) qsu
  rw [(a_su x).gcd_eq_one] at both
  exact hq.ne_one (Nat.eq_one_of_dvd_one both)

theorem s_u : (s x).Coprime (u x) := by
  apply Nat.coprime_of_dvd
  intro q hq qs qu
  have qa := (Nat.dvd_add_iff_right qu).mpr (show q ∣ u x+a x by
    rw [u_eq]; exact dvd_mul_of_dvd_right qs _)
  have both := Nat.dvd_gcd qa qs
  rw [(a_s x).gcd_eq_one] at both
  exact hq.ne_one (Nat.eq_one_of_dvd_one both)

theorem a_t : (a x).Coprime (t x) := by
  have ar : (a x).Coprime (r x) := by
    apply unit_of_add
    apply (Nat.dvd_add_iff_right (dvd_refl (a x))).mpr
    rw [show a x+(r x+1) = r x+a x+1 by omega,r_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) _
  unfold t
  rw [mul_assoc]
  exact ar.mul_right (a_su x)

theorem left : Shape (a x) (r x*s x) (u x) := by
  have ps' := (Nat.zero_lt_of_lt (pa x)).trans (ps x)
  have pu' := ps'.trans (pu x)
  have c := (Nat.coprime_mul_iff_right.mp (r_su x)).2
  exact ⟨Nat.zero_lt_of_lt (pa x),Nat.mul_pos (pu'.trans (pr x)) ps',pu',
    c.mul_left (s_u x),⟨_,left_eq x⟩⟩

theorem right : Shape (a x) (r x*u x) (s x) := by
  have ps' := (Nat.zero_lt_of_lt (pa x)).trans (ps x)
  have pu' := ps'.trans (pu x)
  have c := (Nat.coprime_mul_iff_right.mp (r_su x)).1
  exact ⟨Nat.zero_lt_of_lt (pa x),Nat.mul_pos (pu'.trans (pr x)) pu',ps',
    c.mul_left (s_u x).symm,⟨_,right_eq x⟩⟩

theorem signs (even : 2 ∣ a x) : 4 ∣ L x ∧ 4 ∣ h x+1 := by
  have d : 2 ∣ a x+2 := dvd_add even (dvd_refl _)
  have l : 4 ∣ L x := pow_dvd_pow_of_dvd d 2
  exact ⟨l,by rw [h_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right l _) _⟩

theorem both_one {x p : ℕ} (even : 2 ∣ a x) (hit : 4*t x ∣ p+h x) : 4*t x ∣ 1+p*k x := by
  have d := Nat.mul_dvd_mul (signs x even).1 (dvd_refl (t x))
  apply (Nat.dvd_add_iff_left d).mpr
  rw [show 1+p*k x+L x*t x = (p+h x)*k x by rw [add_mul,rel]; ring]
  exact dvd_mul_of_dvd_left hit _

theorem shared {p : ℕ} (even : 2 ∣ a x) (hit : 4*t x ∣ p+h x) : Shared p (t x) := by
  exact ⟨r x*s x,u x,r x*u x,s x,h x,k x,(left x).pb,(left x).pc,(right x).pb,
    (right x).pc,(left x).bc,(right x).bc,rfl,prod_eq x,
    ⟨_,(left_eq x).trans (mul_comm _ _)⟩,⟨_,(right_eq x).trans (mul_comm _ _)⟩,hit,both_one even hit⟩

end ErdosStraus.Mixed.Seed
