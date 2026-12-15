module

public import ErdosStraus.PlacementUnique
public import ErdosStraus.PlacementEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A change of one coefficient. The same divisor s of pa+b is congruent
to both −1 and −p modulo mab for an arbitrary positive m. These tests are exactly the simultaneous
placements (p,1,1) and (p,1,p) on a common set of labels a,b,c.
-/
public section
namespace ErdosStraus.Flip
open Placement
variable {m p a b s c d : ℕ}

structure Hit (m p a b s : ℕ) : Prop where
  pm : 0 < m
  pa : 0 < a
  pb : 0 < b
  ab : a.Coprime b
  div : s ∣ p*a+b
  two : m*a*b ∣ s+1
  one : m*a*b ∣ s+p

@[expose] def Exists (m p : ℕ) : Prop := ∃ a b s, Hit m p a b s

theorem Hit.diff (f : Hit m p a b s) (hp : 0 < p) : m*a*b ∣ p-1 :=
  (Nat.dvd_add_iff_right f.two).mpr (by rw [show s+1+(p-1) = s+p by omega]; exact f.one)

theorem Hit.modulus (f : Hit m p a b s) (hp : 1 < p) :
    ∃ d, 0 < d ∧ p = 1+m*a*b*d := by
  obtain ⟨d,e⟩ := f.diff (by omega)
  exact ⟨d,Nat.pos_of_mul_pos_left (by rw [← e]; omega),by omega⟩

theorem Hit.cofactor (f : Hit m p a b s) (hp : 1 < p) (ec : p*a+b = s*c) :
    m*a*b ∣ c+a+b := by
  obtain ⟨d,_,ed⟩ := f.modulus hp
  have dv := dvd_mul_of_dvd_left f.two c
  rw [add_mul,one_mul,← ec] at dv
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_right (m*a*b) d) a)).mpr
  rw [show m*a*b*d*a+(c+a+b) = p*a+b+c by rw [ed]; ring]
  exact dv

private theorem transfer (ab : a.Coprime b) (d : a ∣ b+c) : a.Coprime c := by
  apply Nat.coprime_of_dvd
  intro q hq qa qc
  have qb := (Nat.dvd_add_iff_left qc).mpr (dvd_trans qa d)
  have h := Nat.dvd_gcd qa qb
  rw [ab.gcd_eq_one] at h
  exact hq.ne_one (Nat.eq_one_of_dvd_one h)

theorem Hit.targets (f : Hit m p a b s) (hp : 1 < p) (ec : p*a+b = s*c) :
    Shape a b c ∧ Shape b a c ∧ Placement.Hit m p 1 a b c ∧ Placement.Hit m 1 p b a c := by
  have pc := Nat.pos_of_mul_pos_left (show 0 < s*c by rw [← ec]; exact Nat.add_pos_right _ f.pb)
  have dv := f.cofactor hp ec
  have da : a ∣ b+c := (Nat.dvd_add_iff_right (dvd_refl a)).mpr (by
    rw [show a+(b+c) = c+a+b by omega]
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) dv)
  have db : b ∣ a+c := (Nat.dvd_add_iff_right (dvd_refl b)).mpr (by
    rw [show b+(a+c) = c+a+b by omega]
    exact dvd_trans (dvd_mul_left _ _) dv)
  refine ⟨⟨f.pa,f.pb,pc,transfer f.ab.symm db,da⟩,⟨f.pb,f.pa,pc,transfer f.ab da,db⟩,?_,?_⟩
  · unfold Placement.Hit
    rw [one_mul,← add_assoc,ec,show s*c+c = (s+1)*c by ring]
    exact Nat.mul_dvd_mul f.two (dvd_refl _)
  · unfold Placement.Hit
    rw [show 1*b+p*(a+c) = p*a+b+p*c by ring,ec,← add_mul,mul_right_comm m b a]
    exact Nat.mul_dvd_mul f.one (dvd_refl _)

theorem targets_iff (pm : 0 < m) (hp : 1 < p) :
    (∃ s, Hit m p a b s) ↔ ∃ c, Shape a b c ∧ Shape b a c ∧
      Placement.Hit m p 1 a b c ∧ Placement.Hit m 1 p b a c := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨c,ec⟩ := h.div
    exact ⟨c,h.targets hp ec⟩
  rintro ⟨c,sh,_,two,one⟩
  unfold Placement.Hit at two one
  rw [one_mul,← add_assoc] at two
  have dc : c ∣ p*a+b := (Nat.dvd_add_iff_left (dvd_refl c)).mpr
    (dvd_trans (dvd_mul_left _ _) two)
  obtain ⟨s,es⟩ := dc
  rw [mul_comm c] at es
  rw [es,show s*c+c = (s+1)*c by ring,Nat.mul_dvd_mul_iff_right sh.pc] at two
  rw [show 1*b+p*(a+c) = p*a+b+p*c by ring,es,← add_mul,
    mul_right_comm m b a,Nat.mul_dvd_mul_iff_right sh.pc] at one
  exact ⟨s,pm,sh.pa,sh.pb,sh.pairwise.1,⟨c,es⟩,two,one⟩

end ErdosStraus.Flip
