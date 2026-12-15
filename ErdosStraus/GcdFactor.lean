module

public import ErdosStraus.GcdProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An exact congruence test for a prescribed gcd g, distinguished
label a, and residue b ≡ u modulo a. Both kinds use the same proof.
The test on q factors the two shifted terms, one for each label.
-/
public section
namespace ErdosStraus.GcdProfile
open Placement Flip
variable {p A B g a b c u q : ℕ}

@[expose] def value (A B g a : ℕ) : ℕ := B^2 + 4*g*a*(A*a)

structure Test (A B g a u q : ℕ) : Prop where
  div : q ∣ value A B g a
  residue : q+B ≡ 4*g*a*u [MOD 4*g*a*a]

theorem weight_pos (hp : 0 < p) (w : Weights p A B) : 0 < A ∧ 0 < B := by
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Data.shift (r : Data p A B g a b c) (e : q+B = 4*g*a*b) :
    q*c = A*a+B*b := by
  have h := r.eq
  rw [← e,add_mul,mul_add B] at h
  omega

theorem Data.factor (r : Data p A B g a b c) (e : q+B = 4*g*a*b) :
    q*(4*g*a*c) = value A B g a+q*B := by
  calc
    _ = 4*g*a*(q*c) := by ring
    _ = _ := by
      rw [r.shift e,mul_add,show 4*g*a*(B*b) = (q+B)*B by rw [e]; ring]
      unfold value
      ring

theorem Data.test (hp : 0 < p) (r : Data p A B g a b c) (rem : b ≡ u [MOD a]) :
    ∃ q, Test A B g a u q ∧ q+B = 4*g*a*b := by
  obtain ⟨ha,hb⟩ := weight_pos hp r.w
  have h : B < 4*g*a*b := by
    apply Nat.lt_of_mul_lt_mul_right (a := c)
    rw [r.eq,mul_add]
    have := Nat.mul_pos ha r.sh.pa
    omega
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le h.le
  have e : q+B = 4*g*a*b := by omega
  refine ⟨q,⟨?_,by rw [e]; exact rem.mul_left' _⟩,e⟩
  apply (Nat.dvd_add_iff_left (dvd_mul_right q B)).mpr
  rw [← r.factor e]
  exact dvd_mul_right _ _

private theorem scalar_coprime {L : ℕ} (co : B.Coprime L) (e : q+B = L*b) :
    q.Coprime L := by
  apply Nat.coprime_of_dvd
  intro z pr dq dl
  have db := (Nat.dvd_add_iff_right dq).mpr (show z ∣ q+B by
    rw [e]; exact dvd_mul_of_dvd_left dl b)
  exact pr.ne_one (Nat.eq_one_of_dvd_one (by rw [← co.gcd_eq_one]; exact Nat.dvd_gcd db dl))

theorem Test.recover (hp : p.Prime) (w : Weights p A B) (pg : 0 < g)
    (pa : 0 < a) (co : u.Coprime a) (unit : B.Coprime (4*g*a)) (t : Test A B g a u q) :
    ∃ b c, Data p A B g a b c ∧ b ≡ u [MOD a] ∧ q+B = 4*g*a*b := by
  obtain ⟨ha,hb⟩ := weight_pos hp.pos w
  have pos : 0 < 4*g*a := by positivity
  obtain ⟨b,eq⟩ := (t.residue.dvd_iff (dvd_mul_right (4*g*a) a)).mpr
    (dvd_mul_right _ _)
  have pb := Nat.pos_of_mul_pos_left (show 0 < 4*g*a*b by rw [← eq]; omega)
  have rem : b ≡ u [MOD a] := Nat.ModEq.mul_left_cancel' pos.ne' (by rw [← eq]; exact t.residue)
  have cb : b.Coprime a := by rw [Nat.coprime_iff_gcd_eq_one,rem.gcd_eq]; exact co.gcd_eq_one
  have raw : q ∣ 4*g*a*(A*a+B*b) := by
    rw [show 4*g*a*(A*a+B*b) = value A B g a+q*B by
      rw [mul_add,show 4*g*a*(B*b) = (q+B)*B by rw [eq]; ring]
      unfold value
      ring]
    exact dvd_add t.div (dvd_mul_right q B)
  obtain ⟨c,ec⟩ := (scalar_coprime unit eq).dvd_mul_left.mp raw
  have pc := Nat.pos_of_mul_pos_left (show 0 < q*c by rw [← ec]; positivity)
  have e : 4*g*a*b*c = A*a+B*(b+c) := by rw [← eq,add_mul,mul_add B,← ec,add_assoc]
  have hit : Placement.Hit 4 A B a b c := ⟨g,by rw [← e]; ring⟩
  obtain ⟨div,dg⟩ := target_divisors hp pa pb pc w hit
  have bc : b.Coprime c := Nat.eq_one_of_dvd_one (by
    rw [← cb.gcd_eq_one]; exact Nat.dvd_gcd (Nat.gcd_dvd_left b c) dg)
  exact ⟨b,c,⟨w,pg,⟨pa,pb,pc,bc,div⟩,e⟩,rem,eq⟩

theorem factor_iff (hp : p.Prime) (w : Weights p A B) (pg : 0 < g)
    (pa : 0 < a) (co : u.Coprime a) (unit : B.Coprime (4*g*a)) :
    (∃ b c, Data p A B g a b c ∧ b ≡ u [MOD a]) ↔ ∃ q, Test A B g a u q := by
  constructor
  · rintro ⟨_,_,r,h⟩
    obtain ⟨q,t,_⟩ := r.test hp.pos h
    exact ⟨q,t⟩
  · rintro ⟨_,t⟩
    obtain ⟨b,c,r,h,_⟩ := t.recover hp w pg pa co unit
    exact ⟨b,c,r,h⟩

end ErdosStraus.GcdProfile
