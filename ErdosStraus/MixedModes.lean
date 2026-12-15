module

public import ErdosStraus.MixedFamily
public import ErdosStraus.PlacementUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Independently prescribing both types at one product. A shift in one
row forces its inverse in the other. By putting that inverse above t+1
we rule out *every* factorization in the other row.
-/
public section
namespace ErdosStraus.Mixed
open Placement
section
variable {t p q h k : ℕ}

@[expose] def Factors (t h : ℕ) : Prop :=
  ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ b.Coprime c ∧ b*c = t ∧ h ∣ b+c

@[expose] def Two (p t : ℕ) : Prop := ∃ h, Factors t h ∧ 4*t ∣ p+h
@[expose] def One (p t : ℕ) : Prop := ∃ k, Factors t k ∧ 4*t ∣ 1+p*k

theorem shared_both : Shared p t ↔ Two p t ∧ One p t := by
  constructor
  · rintro ⟨b,c,d,e,h,k,pb,pc,pd,pe,bc,de,left,right,dh,dk,two,one⟩
    exact ⟨⟨h,⟨b,c,pb,pc,bc,left,dh⟩,two⟩,⟨k,⟨d,e,pd,pe,de,right,dk⟩,one⟩⟩
  rintro ⟨⟨h,⟨b,c,pb,pc,bc,left,dh⟩,two⟩,⟨k,⟨d,e,pd,pe,de,right,dk⟩,one⟩⟩
  exact ⟨b,c,d,e,h,k,pb,pc,pd,pe,bc,de,left,right,dh,dk,two,one⟩

theorem factors_size (d : Factors t h) : 0 < h ∧ h ≤ t+1 := by
  obtain ⟨b,c,pb,pc,bc,rfl,dh⟩ := d
  have s : Shape 1 b c := ⟨by decide,pb,pc,bc,one_dvd _⟩
  exact ⟨Nat.pos_of_dvd_of_pos dh (add_pos pb pc),(Nat.le_of_dvd (add_pos pb pc) dh).trans s.bound⟩

theorem two_iff (ht : 0 < t) (ph : 0 < h) (lh : h ≤ 4*t)
    (hit : 4*t ∣ p+h) : Two p t ↔ Factors t h := by
  refine ⟨?_,fun d => ⟨h,d,hit⟩⟩
  rintro ⟨j,d,hj⟩
  have ⟨pj,lj⟩ := factors_size d
  have eq : h = j := same_divisor (A := p) (B := 1) (.inr rfl) ph pj lh
    (by omega) (by rwa [one_mul]) (by rwa [one_mul])
  rwa [eq]

theorem one_iff (ht : 0 < t) (pk : 0 < k) (lk : k ≤ 4*t)
    (hit : 4*t ∣ 1+p*k) : One p t ↔ Factors t k := by
  refine ⟨?_,fun d => ⟨k,d,hit⟩⟩
  rintro ⟨j,d,hj⟩
  have ⟨pj,lj⟩ := factors_size d
  have eq := same_divisor (.inl rfl) pk pj lk (by omega) hit hj
  rwa [eq]

theorem neither (ht : 0 < t) (rem : p ≡ 1 [MOD 4*t]) :
    ¬Two p t ∧ ¬One p t := by
  constructor
  · rintro ⟨u,d,hit⟩
    have le := factors_size d
    have dv := ((rem.add_right u).dvd_iff (dvd_refl _)).mp hit
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dv
  · rintro ⟨u,d,hit⟩
    have le := factors_size d
    have dv := (((rem.mul_right u).add_left 1).dvd_iff (dvd_refl _)).mp hit
    rw [one_mul] at dv
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dv

end

namespace Seed
variable {x p q : ℕ}

/-- A second, simpler factorization 1 · t permits shifts dividing a. -/
theorem a_div (x : ℕ) : a x ∣ t x+1 := by
  have dr : a x ∣ r x+1 := by
    apply (Nat.dvd_add_iff_right (dvd_refl (a x))).mpr
    rw [show a x+(r x+1) = r x+a x+1 by omega,r_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) _
  unfold t
  rw [mul_assoc,aux_one,mul_add,mul_one,add_assoc]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) _) _) _) dr

structure Solo (x q : ℕ) : Prop where
  rem : q%4 = 3
  div : q ∣ a x
  prev : q-1 ∣ a x

namespace Solo
variable (l : Solo x q)
include l

theorem pos : 2 < q := by have := l.rem; omega

theorem low : q < t x := (Nat.le_of_dvd (Nat.zero_lt_of_lt (pa x)) l.div).trans_lt (pt x)

theorem factors : Factors (t x) q :=
  ⟨1,t x,by decide,Nat.zero_lt_of_lt (pt x),Nat.coprime_one_left _,one_mul _,
    by rw [add_comm]; exact dvd_trans l.div (a_div x)⟩

theorem coprime : q.Coprime (t x) := (a_t x).of_dvd_left l.div

theorem off : (q-1).Coprime (t x) := (a_t x).of_dvd_left l.prev

theorem inverse : ∃ z : ℕ, t x+1 < z ∧ z ≤ 4*t x ∧ q*z = 1+(q+1)*t x := by
  obtain ⟨d,ed⟩ := dvd_trans l.div (a_div x)
  have gd : 1 < d := by
    by_contra! le
    have hi := Nat.mul_le_mul_left q le
    rw [mul_one,← ed] at hi
    have := l.low
    omega
  have wd := Nat.le_of_dvd (by omega : 0 < t x+1) (show d ∣ t x+1 from ⟨q,
    ed.trans (mul_comm _ _)⟩)
  have g := pt x
  refine ⟨t x+d,by omega,by omega,?_⟩
  rw [mul_add,← ed]; ring

theorem two_only (hit : 4*t x ∣ p+q) : Two p (t x) ∧ ¬One p (t x) := by
  obtain ⟨z,hi,le,eq⟩ := l.inverse
  have dl := Nat.mul_dvd_mul (show 4 ∣ q+1 by have := l.rem; omega) (dvd_refl (t x))
  have dv : 4*t x ∣ 1+p*z := by
    apply (Nat.dvd_add_iff_left dl).mpr
    rw [show 1+p*z+(q+1)*t x = (p+q)*z by rw [add_mul p q,eq]; ring]
    exact dvd_mul_of_dvd_left hit _
  refine ⟨⟨q,l.factors,hit⟩,fun u => ?_⟩
  exact hi.not_ge (factors_size ((one_iff (Nat.zero_lt_of_lt (pt x)) (by omega) le dv).mp u)).2

theorem one_only (hit : 4*t x ∣ 1+p*q) : ¬Two p (t x) ∧ One p (t x) := by
  obtain ⟨z,hi,le,eq⟩ := l.inverse
  have dl := Nat.mul_dvd_mul (show 4 ∣ q+1 by have := l.rem; omega) (dvd_refl (t x))
  have dv : 4*t x ∣ p+z := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right dl p)).mpr
    rw [show p+z+p*((q+1)*t x) = (1+p*q)*z by
      rw [add_mul 1 (p*q),one_mul,mul_assoc p q,eq]; ring]
    exact dvd_mul_of_dvd_left hit _
  refine ⟨fun u => ?_,q,l.factors,hit⟩
  exact hi.not_ge (factors_size ((two_iff (Nat.zero_lt_of_lt (pt x)) (by omega) le dv).mp u)).2

end Solo
end Seed
end ErdosStraus.Mixed
