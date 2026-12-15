module

public import ErdosStraus.CoordinateSplit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A denominator divisible by p admits two interpretations. It may itself
be close to a rational slope, or its quotient by p may be close to one.
The latter case also forces a short index within the given triple.
-/
public section
namespace ErdosStraus.Coordinate

/-- A rational slope C/E and a signed integer offset D of height at most H. -/
structure Rule (p w H : ℕ) where
  C : ℕ
  E : ℕ
  D : ℤ
  num : 0 < C
  denom : 0 < E
  csmall : C ≤ H
  esmall : E ≤ H
  dsmall : D.natAbs ≤ H
  fit : (E : ℤ)*w = (C : ℤ)*p+D

variable {p x w t u q H : ℕ}

namespace Rule

@[expose] def R (r : Rule p t H) : ℤ := 4*r.D-r.E

theorem R_small (r : Rule p t H) : r.R.natAbs ≤ 5*H := by
  have := r.esmall
  have := r.dsmall
  unfold R
  omega

theorem q_eq (r : Rule p t H) (ht : 0 < t) :
    (r.E : ℤ)*↑(4*t-1 : ℕ) = 4*(r.C : ℤ)*p+r.R := by
  rw [show (↑(4*t-1 : ℕ) : ℤ) = 4*t-1 by omega]
  unfold R
  linear_combination 4*r.fit

theorem height_lt (big : 300*H^5 < p) : 300*H < p := by
  have := Nat.le_self_pow (show 5 ≠ 0 by decide) H
  omega

theorem scaled_bound (r : Rule p t H) (ht : 0 < t) :
    4*p ≤ H*(4*t-1)+5*H := by
  have h : 4*(r.C : ℤ)*p ≤ (r.E : ℤ)*↑(4*t-1 : ℕ)+5*H := by
    have := r.q_eq ht
    have := r.R_small
    omega
  have g : 4*r.C*p ≤ r.E*(4*t-1)+5*H := by exact_mod_cast h
  have a := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 4 r.num)
  have b := Nat.mul_le_mul_right (4*t-1) r.esmall
  omega

theorem scaled_large (r : Rule p t H) (ht : 0 < t) (big : 300*H^5 < p) :
    260*H^4 < 4*t-1 := by
  have h := r.scaled_bound ht
  by_contra! low
  have a := Nat.mul_le_mul_left H low
  rw [show H*(260*H^4)=260*H^5 by ring] at a
  have := height_lt big
  omega

theorem constant (r : Rule p (p*t) H) (big : 300*H^5 < p) : t ≤ H := by
  have dv : (p : ℤ) ∣ r.D := by
    refine ⟨(r.E : ℤ)*t-r.C,?_⟩
    have h := r.fit
    push_cast at h
    linear_combination -h
  rw [Int.natCast_dvd] at dv
  have z : r.D = 0 := by
    by_contra bad
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr bad) dv
    have := r.dsmall
    have := height_lt big
    omega
  have e := r.fit
  rw [z,add_zero] at e
  have f : r.E*(p*t)=r.C*p := by exact_mod_cast e
  have hp : 0 < p := by omega
  rw [mul_left_comm,mul_comm r.C] at f
  exact (Nat.le_mul_of_pos_left _ r.denom).trans
    ((Nat.eq_of_mul_eq_mul_left hp f).le.trans r.csmall)

theorem last (r : Rule p t H) (ht : 0 < t) (big : 300*H^5 < p) {v : ℕ}
    (h : 4*t=p*v+1) : v ≤ H := by
  have e := r.q_eq ht
  rw [show 4*t-1=p*v by omega] at e
  push_cast at e
  have dv : (p : ℤ) ∣ r.R := by
    refine ⟨(r.E : ℤ)*v-4*r.C,?_⟩
    linear_combination -e
  rw [Int.natCast_dvd] at dv
  have z : r.R = 0 := by
    by_contra bad
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr bad) dv
    have := r.R_small
    have := height_lt big
    omega
  have E : 4 ≤ r.E := by
    unfold R at z
    have := r.denom
    omega
  rw [z,add_zero] at e
  have f : r.E*(p*v)=4*r.C*p := by exact_mod_cast e
  have hp : 0 < p := by omega
  rw [mul_left_comm,mul_comm (4*r.C)] at f
  have := Nat.eq_of_mul_eq_mul_left hp f
  have := Nat.mul_le_mul_right v E
  have := r.csmall
  omega

end Rule

namespace Double
variable (s : Double p x t u q) (r : Rule p t H)
include s r

/-- The correction R must be positive when the first factor is smaller.
The other half of the argument uses the companion factor m. -/
private theorem positive_small (lo : 4 ≤ H) (big : 300*H^5 < p)
    (le : s.d ≤ t) : 0 < r.R := by
  by_contra! nonpos
  let i : ℤ := 4*(r.C : ℤ)*q-r.E
  let Q : ℤ := ↑(4*t-1 : ℕ)
  have ht := s.ht
  have hq : Q = 4*t-1 := by unfold Q; omega
  have qp : 0 < Q := by omega
  have sf : Q*q=(p : ℤ)+4*s.d := by unfold Q; exact_mod_cast s.first
  have eq : 16*(r.C : ℤ)*s.d-r.R = i*Q := by
    unfold i Q
    unfold Q at sf
    linear_combination r.q_eq ht - 4*(r.C : ℤ)*sf
  have cp : 0 < (r.C : ℤ) := by exact_mod_cast r.num
  have dp : 0 < (s.d : ℤ) := by exact_mod_cast s.hd
  have ip : 0 < i := by
    have z : 0 < i*Q := by rw [← eq]; exact sub_pos.mpr (lt_of_le_of_lt nonpos (by positivity))
    exact pos_of_mul_pos_left z qp.le
  have b : i ≤ 7*(H : ℤ) := by
    apply le_of_mul_le_mul_right _ qp
    rw [← eq]
    have b : (r.C : ℤ)*s.d ≤ (H : ℤ)*t := by exact_mod_cast Nat.mul_le_mul r.csmall le
    have b' := r.R_small
    have b'' : (H : ℤ) ≤ (H : ℤ)*t := by exact_mod_cast Nat.le_mul_of_pos_right H ht
    rw [hq,show 7*(H : ℤ)*(4*t-1)=28*((H : ℤ)*t)-7*H by ring,
      show 16*(r.C : ℤ)*s.d=16*((r.C : ℤ)*s.d) by ring]
    omega
  have dm : (s.d : ℤ)*s.m=(t : ℤ)^2 := by exact_mod_cast s.product
  have f : r.R-i=16*(r.C : ℤ)*s.d-4*i*t := by linear_combination -eq-i*hq
  have dv : (s.d : ℤ) ∣ (r.R-i)^2 := by
    rw [f]
    refine ⟨256*(r.C : ℤ)^2*s.d-128*r.C*i*t+16*i^2*s.m,?_⟩
    linear_combination -16*i^2*dm
  rw [Int.natCast_dvd,Int.natAbs_pow] at dv
  have n : 0 < (r.R-i).natAbs := Int.natAbs_pos.mpr (by omega)
  have ub : s.d ≤ 144*H^2 := by
    calc
      _ ≤ _ := Nat.le_of_dvd (pow_pos n 2) dv
      _ ≤ (12*H)^2 := Nat.pow_le_pow_left (by have := r.R_small; omega) _
      _ = _ := by ring
  have lim : 4*t-1 ≤ 2304*H^3+5*H := by
    have e : (r.C : ℤ)*s.d ≤ (H : ℤ)*(144*H^2) := by exact_mod_cast Nat.mul_le_mul r.csmall ub
    have b' : Q ≤ i*Q := le_mul_of_one_le_left qp.le (by omega)
    have b'' := r.R_small
    have lim' : Q ≤ 2304*(H : ℤ)^3+5*H := by
      rw [show (H : ℤ)*(144*H^2)=144*(H : ℤ)^3 by ring] at e
      rw [show 16*(r.C : ℤ)*s.d=16*((r.C : ℤ)*s.d) by ring] at eq
      omega
    unfold Q at lim'
    exact_mod_cast lim'
  have low := r.scaled_bound ht
  have v := Nat.mul_le_mul_left H lim
  rw [show H*(2304*H^3+5*H)=2304*H^4+5*H^2 by ring] at v
  have w := Nat.mul_le_mul_right (H^4) lo
  rw [show H*H^4=H^5 by ring] at w
  have := Nat.le_self_pow (by decide : 4 ≠ 0) H
  have := Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 2 ≤ 4)
  omega

private theorem small_centre (big : 300*H^5 < p) (dle : s.d ≤ t) : q ≤ H := by
  have h := r.scaled_bound s.ht
  have f := s.first
  have g := Rule.height_lt big
  by_contra! high
  have b := Nat.mul_le_mul_left (4*t-1) (show H+1 ≤ q by omega)
  rw [mul_add,mul_one,mul_comm (4*t-1) H] at b
  omega

private theorem parameter :
    ∃ j : ℤ, (r.C : ℤ)-r.R*s.m = j*↑(4*t-1 : ℕ) := by
  have e : (↑(4*t-1 : ℕ) : ℤ)*↑(4*u-1 : ℕ) = 4*(p : ℤ)*s.m+1 := by
    exact_mod_cast s.dual
  refine ⟨(r.C : ℤ)*↑(4*u-1 : ℕ)-(r.E : ℤ)*s.m,?_⟩
  linear_combination (s.m : ℤ)*r.q_eq s.ht - (r.C : ℤ)*e

private theorem parameter_small {j : ℤ}
    (f : (r.C : ℤ)-r.R*s.m = j*↑(4*t-1 : ℕ)) (le : s.m ≤ t) :
    j.natAbs ≤ 2*H := by
  have ht := s.ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*t-1 by omega)
  calc
    _ = (j*↑(4*t-1 : ℕ)).natAbs := by rw [Int.natAbs_mul]; rfl
    _ = ((r.C : ℤ)-r.R*s.m).natAbs := by rw [f]
    _ ≤ (r.C : ℤ).natAbs + (r.R*s.m).natAbs := Int.natAbs_sub_le _ _
    _ = r.C+r.R.natAbs*s.m := by rw [Int.natAbs_mul]; rfl
    _ ≤ H+5*H*t := Nat.add_le_add r.csmall (Nat.mul_le_mul r.R_small le)
    _ = H*(1+5*t) := by ring
    _ ≤ H*(2*(4*t-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem parameter_cases (big : 300*H^5 < p) {j : ℤ}
    (f : (r.C : ℤ)-r.R*s.m = j*↑(4*t-1 : ℕ)) (le : s.m ≤ t) :
    j = 0 ∨ j = -(r.C : ℤ) := by
  have ht := s.ht
  have b := s.parameter_small r f le
  rw [show (↑(4*t-1 : ℕ) : ℤ) = 4*t-1 by omega] at f
  have h : (r.C : ℤ)+j = r.R*s.m+4*j*t := by linear_combination f
  have g : (s.d : ℤ)*s.m = (t : ℤ)^2 := by exact_mod_cast s.product
  have dv : (s.m : ℤ) ∣ ((r.C : ℤ)+j)^2 := by
    rw [h]
    refine ⟨r.R^2*s.m+8*r.R*j*t+16*j^2*s.d,?_⟩
    linear_combination -16*j^2*g
  rw [Int.natCast_dvd,Int.natAbs_pow] at dv
  by_cases neg : j = -(r.C : ℤ)
  · exact .inr neg
  have n : 0 < ((r.C : ℤ)+j).natAbs := Int.natAbs_pos.mpr (by omega)
  have ub : s.m ≤ 9*H^2 := by
    calc
      _ ≤ _ := Nat.le_of_dvd (pow_pos n 2) dv
      _ ≤ (3*H)^2 := Nat.pow_le_pow_left (by have := r.csmall; omega) _
      _ = _ := by ring
  left
  by_contra bad
  have hh := r.num.trans_le r.csmall
  have hi := r.scaled_large ht big
  have small : 4*t-1 ≤ 46*H^4 := by
    calc
      _ ≤ j.natAbs*(4*t-1) := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr bad)
      _ = (j*(4*(t : ℤ)-1)).natAbs := by
        rw [Int.natAbs_mul,show (4*(t : ℤ)-1).natAbs=4*t-1 by omega]
      _ = ((r.C : ℤ)-r.R*s.m).natAbs := by rw [f]
      _ ≤ (r.C : ℤ).natAbs + (r.R*s.m).natAbs := Int.natAbs_sub_le _ _
      _ = r.C+r.R.natAbs*s.m := by rw [Int.natAbs_mul]; rfl
      _ ≤ H+5*H*(9*H^2) := Nat.add_le_add r.csmall (Nat.mul_le_mul r.R_small ub)
      _ = H+45*H^3 := by ring
      _ ≤ _ := by
        have := Nat.le_self_pow (by decide : 4 ≠ 0) H
        have := Nat.pow_le_pow_right hh (by decide : 3 ≤ 4)
        omega
  omega

/-- If the quotient t is close to a rational slope, the same triple
has either a small first shift q or a small opposite multiplier u. -/
theorem scaled_strong (big : 300*H^5 < p) :
    (q ≤ H ∨ u ≤ H) ∧ (4 ≤ H → 0 < r.R) := by
  by_cases small : s.d ≤ t
  · exact ⟨.inl (s.small_centre r big small),fun lo => s.positive_small r lo big small⟩
  have le : s.m ≤ t := by
    by_contra! large
    have b := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge small) large
    rw [s.product,pow_two] at b
    exact (lt_irrefl _ b)
  obtain ⟨j,f⟩ := s.parameter r
  let Q : ℤ := ↑(4*t-1 : ℕ)
  have qt : Q = 4*t-1 := by unfold Q; have := s.ht; omega
  have qp : 0 < Q := by have := s.ht; omega
  have re : (r.E : ℤ)*Q = 4*(r.C : ℤ)*p+r.R := r.q_eq s.ht
  have de : r.R+(r.E : ℤ) = 4*r.D := by unfold Rule.R; ring
  rcases s.parameter_cases r big f le with h | h
  · rw [h,zero_mul,sub_eq_zero] at f
    have su : Q*u=(p : ℤ)*s.m+t := by unfold Q; exact_mod_cast s.second
    have g : r.R*u = r.D := by
      apply mul_left_cancel₀ (show 4*Q ≠ 0 by positivity)
      linear_combination 4*r.R*su - 4*(p : ℤ)*f - re - r.R*qt + Q*de
    have rp : 0 < r.R := by
      have h : 0 < r.R*s.m := by rw [← f]; exact_mod_cast r.num
      exact pos_of_mul_pos_left h (by positivity)
    refine ⟨.inr ?_,fun _ => rp⟩
    have hi := r.dsmall
    have h : (u : ℤ) ≤ r.D := by
      rw [← g]
      exact le_mul_of_one_le_left (by positivity) (by omega)
    omega
  · have e : r.R*s.m=4*r.C*t := by
      change (r.C : ℤ)-r.R*s.m=j*Q at f
      rw [h] at f
      linear_combination -f + (r.C : ℤ)*qt
    have rp : 0 < r.R := by
      have h : 0 < r.R*s.m := by
        rw [e]
        have := r.num
        have := s.ht
        positivity
      exact pos_of_mul_pos_left h (by positivity)
    refine ⟨.inl ?_,fun _ => rp⟩
    have eq : r.R*t = 4*r.C*s.d := by
      have dm : (s.d : ℤ)*s.m=(t : ℤ)^2 := by exact_mod_cast s.product
      apply mul_right_cancel₀ (show (t : ℤ) ≠ 0 by have := s.ht; omega)
      linear_combination (s.d : ℤ)*e - r.R*dm
    have sf : Q*q=(p : ℤ)+4*s.d := by unfold Q; exact_mod_cast s.first
    have g : (r.C : ℤ)*q = r.D := by
      apply mul_left_cancel₀ (show 4*Q ≠ 0 by positivity)
      linear_combination 4*(r.C : ℤ)*sf - 4*eq - re - r.R*qt + Q*de
    have hi := r.dsmall
    have h : (q : ℤ) ≤ r.D := by
      rw [← g]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast r.num)
    omega

theorem scaled (big : 300*H^5 < p) : q ≤ H ∨ u ≤ H :=
  (s.scaled_strong r big).1

end Double
end ErdosStraus.Coordinate
