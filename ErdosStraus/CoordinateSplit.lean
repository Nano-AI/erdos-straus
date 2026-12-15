module

public import ErdosStraus.CoordinateLine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Keep track of the given triple when two denominators are multiples of p.
The split parameters d and m are attached to that triple. No minimality
or ordering condition on the distinguished multiple is imposed.
-/
public section
namespace ErdosStraus.Coordinate
variable {p x y z t u q H : ℕ}

@[expose] def Represents (p x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = p*(y*z+x*z+x*y)

namespace Represents
theorem occurs (h : Represents p x y z) : Occurs p x :=
  ⟨h.1,y,z,h.2⟩

theorem swap (h : Represents p x y z) : Represents p y x z := by
  obtain ⟨hx,hy,hz,e⟩ := h
  exact ⟨hy,hx,hz,by rw [mul_right_comm 4 y x,e]; ring⟩

theorem flip (h : Represents p x y z) : Represents p x z y := by
  obtain ⟨hx,hy,hz,e⟩ := h
  exact ⟨hx,hz,hy,by rw [mul_right_comm (4*x) z y,e]; ring⟩

theorem rotate (h : Represents p x y z) : Represents p y z x := h.swap.flip

/-- At least one denominator is divisible by p. -/
theorem some_multiple (h : Represents p x y z) (hp : p.Prime) (hm : p%4 = 1) :
    p ∣ x ∨ p ∣ y ∨ p ∣ z := by
  have d : p ∣ 4*(x*(y*z)) := ⟨_,by rw [← mul_assoc x,← mul_assoc,← mul_assoc,h.2.2.2]⟩
  have h4 : ¬p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
  simpa only [hp.dvd_mul] using (hp.dvd_mul.mp d).resolve_left h4

theorem not_three (h : Represents p x (p*t) (p*u)) : ¬ p ∣ x := by
  rintro ⟨k,rfl⟩
  obtain ⟨hx,hy,hz,e⟩ := h
  have hp := Nat.pos_of_mul_pos_right hx
  have hk := Nat.pos_of_mul_pos_left hx
  have ht := Nat.pos_of_mul_pos_left hy
  have hu := Nat.pos_of_mul_pos_left hz
  have g : 4*(k*t*u) = t*u+k*u+k*t := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 3)
    calc
      _ = 4*(p*k)*(p*t)*(p*u) := by ring
      _ = _ := by rw [e]; ring
  have a : t*u ≤ k*t*u := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hk
  have b : k*u ≤ k*t*u := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right k ht)
  have c := Nat.le_mul_of_pos_right (k*t) hu
  have : 0 < k*t*u := by positivity
  omega

end Represents

/-- The shift q belongs to the nonmultiple x, and d belongs to t. -/
structure Double (p x t u q : ℕ) where
  d : ℕ
  m : ℕ
  hp : 0 < p
  hx : 0 < x
  ht : 0 < t
  hu : 0 < u
  hq : 0 < q
  hd : 0 < d
  hm : 0 < m
  shift : 4*x = p+q
  balance : q*t*u=x*(t+u)
  off : q*t = x+d
  product : d*m = t^2
  first : (4*t-1)*q = p+4*d
  second : (4*t-1)*u = p*m+t
  dual : (4*t-1)*(4*u-1) = 4*p*m+1

namespace Double

theorem exists_of_rep (hp : p.Prime) (h : Represents p x (p*t) (p*u))
    (hs : 4*x = p+q) : Nonempty (Double p x t u q) := by
  have hx := h.1
  have ht := Nat.pos_of_mul_pos_left h.2.1
  have hu := Nat.pos_of_mul_pos_left h.2.2.1
  have hq : 0 < q := by have := h.occurs.lower hp.pos; omega
  have nx := h.not_three
  have g := slice_equation hs h.2.2.2
  have bal : q*t*u = x*(t+u) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
    calc
      _ = q*(p*t)*(p*u) := by ring
      _ = _ := by rw [g]; ring
  have lt : x < q*t := by
    apply Nat.lt_of_mul_lt_mul_right (a := u)
    rw [bal]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hx
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
  have dp : 0 < d := by omega
  have du : d*u = x*t := by rw [hd,add_mul,mul_add,add_comm (x*u)] at bal; omega
  have cq : x.Coprime q := by
    refine Nat.coprime_of_dvd fun r hr rx rq => ?_
    have rp : r ∣ p := (Nat.dvd_add_iff_left rq).mpr (by
      rw [← hs]; exact Nat.dvd_mul_left_of_dvd rx _)
    exact hr.ne_one (Nat.eq_one_of_dvd_one (by
      rw [← (hp.coprime_iff_not_dvd.mpr nx).gcd_eq_one]
      exact Nat.dvd_gcd rp rx))
  have cd : d.Coprime q := by
    refine Nat.coprime_of_dvd fun r hr rd rq => ?_
    have rx : r ∣ x := (Nat.dvd_add_iff_left rd).mpr (by
      rw [← hd]; exact Nat.dvd_mul_right_of_dvd rq _)
    exact hr.ne_one (Nat.eq_one_of_dvd_one (by
      rw [← cq.gcd_eq_one]
      exact Nat.dvd_gcd rx rq))
  have dv : d ∣ t^2 := by
    apply cd.dvd_of_dvd_mul_left
    rw [pow_two,← mul_assoc,hd,add_mul,← du]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨m,dm⟩ := dv
  have mp := Nat.pos_of_mul_pos_left (show 0 < d*m by rw [← dm]; positivity)
  have first : (4*t-1)*q = p+4*d := by
    have f : (4*t-1)*q+q = 4*(q*t) := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,show 4*t-1+1=4*t by omega]; ring
    omega
  have ux : x*m=t*u := by
    apply Nat.eq_of_mul_eq_mul_left ht
    calc
      _ = d*u*m := by rw [du]; ring
      _ = t^2*u := by rw [dm]; ring
      _ = _ := by ring
  have second : (4*t-1)*u = p*m+t := by
    have g : 4*t*u+u = p*m+t+u+u := by
      rw [mul_assoc,← ux,← mul_assoc,hs,add_mul]
      have e : q*m = t+u := by
        apply Nat.eq_of_mul_eq_mul_left hx
        calc
          _ = q*(x*m) := by ring
          _ = _ := by rw [ux,← mul_assoc,bal]
      rw [e]; ring
    rw [show 4*t=(4*t-1)+1 by omega,add_mul,one_mul] at g
    omega
  have dual : (4*t-1)*(4*u-1) = 4*p*m+1 := by
    have f : (4*t-1)*(4*u-1)+(4*t-1) = 4*((4*t-1)*u) := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,show 4*u-1+1=4*u by omega]; ring
    rw [mul_assoc 4 p]
    omega
  exact ⟨⟨d,m,hp.pos,hx,ht,hu,hq,dp,mp,hs,bal,hd,dm.symm,first,second,dual⟩⟩

variable (s : Double p x t u q)

include s in
theorem smaller (le : t ≤ u) : q*t ≤ 2*x := by
  apply Nat.le_of_mul_le_mul_right _ s.hu
  rw [s.balance,show 2*x*u=x*(u+u) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The smaller multiple is also fixed once the affine data are given.
In particular the signed offset is positive. -/
theorem rigid (r : Line p x q H) (le : t ≤ u) (big : 300*H^5 < p) :
    r.A*t = r.C ∧ r.D = (r.A : ℤ)*s.d := by
  have pos := r.denom.trans_le r.esmall
  have ht := r.j_small s.hq (s.smaller le)
  have hd := Nat.le_of_dvd (pow_pos s.ht 2) (show s.d ∣ t^2 from ⟨s.m,s.product.symm⟩)
  have ed : r.E*s.d ≤ 16*H^3 := by
    calc
      _ ≤ H*(4*H)^2 := Nat.mul_le_mul r.esmall (hd.trans (Nat.pow_le_pow_left ht 2))
      _ = _ := by ring
  have h2 : (4*t-1)*r.D.natAbs ≤ 16*H^3 := by
    calc
      _ ≤ 16*H*H := Nat.mul_le_mul (by omega) r.dsmall
      _ = 16*H^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  have ofeq : (q : ℤ)*t=x+(s.d : ℤ) := by exact_mod_cast s.off
  have f : ((r.A : ℤ)*t-r.C)*p = (r.E : ℤ)*s.d-(4*(t : ℤ)-1)*r.D := by
    linear_combination (t : ℤ)*r.p_eq+(r.E : ℤ)*ofeq+r.fit
  have h3 : ((r.A : ℤ)*t-r.C).natAbs*p ≤ 32*H^3 := by
    have z : (4*(t : ℤ)-1).natAbs = 4*t-1 := by have := s.ht; omega
    calc
      _ = (((r.A : ℤ)*t-r.C)*p).natAbs := by rw [Int.natAbs_mul]; rfl
      _ ≤ ((r.E : ℤ)*s.d).natAbs+((4*(t : ℤ)-1)*r.D).natAbs := by
        rw [f]; exact Int.natAbs_sub_le _ _
      _ = r.E*s.d+(4*t-1)*r.D.natAbs := by rw [Int.natAbs_mul,Int.natAbs_mul,z]; rfl
      _ ≤ _ := by omega
  have h : (r.A : ℤ)*t-r.C=0 := by
    by_contra bad
    have b := Nat.le_mul_of_pos_left p (Int.natAbs_pos.mpr bad)
    have := Nat.pow_le_pow_right pos (by decide : 3 ≤ 5)
    omega
  have eq : r.A*t = r.C := by exact_mod_cast sub_eq_zero.mp h
  refine ⟨eq,?_⟩
  have dt : (r.A : ℤ)*((q : ℤ)*t-x) = r.D := by
    linear_combination (q : ℤ)*h-r.x_eq
  rw [ofeq,add_sub_cancel_left] at dt
  exact dt.symm

end Double
end ErdosStraus.Coordinate
