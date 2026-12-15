module

public import ErdosStraus.FlipAll
public import ErdosStraus.PlacementSign
public import ErdosStraus.Tower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The common divisor of all three denominators. In the standard
normalization it is exactly g. In Type I it has Jacobi symbol −1
modulo p. In particular, no Type I solution can have square gcd.
-/
public section
namespace ErdosStraus.GcdProfile
open Placement Flip Coordinate
open scoped NumberTheorySymbols

variable {p A B g a b c x y z : ℕ}

/-- The coefficient A occurs once, B twice. The corresponding
denominators carry B once and A twice. -/
structure Data (p A B g a b c : ℕ) : Prop where
  w : Weights p A B
  pg : 0 < g
  sh : Shape a b c
  eq : 4*g*a*b*c = A*a+B*(b+c)

@[expose] def core (g a b c : ℕ) : Tower.Row := ⟨g*b*c,g*a*c,g*a*b⟩

namespace Data
variable (r : Data p A B g a b c)
include r

theorem rep (hp : 0 < p) :
    Represents p (B*(g*b*c)) (A*(g*a*c)) (A*(g*a*b)) := by
  rcases r.w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [one_mul]
    exact two_rep hp r.sh r.pg r.eq
  · rw [one_mul,one_mul]
    exact one_rep hp r.sh r.pg r.eq

theorem reduced {h : ℕ} (e : b+c = a*h) : 4*g*(b*c) = A+B*h := by
  apply Nat.eq_of_mul_eq_mul_left r.sh.pa
  calc
    _ = 4*g*a*b*c := by ring
    _ = _ := by rw [r.eq,e]; ring

theorem a_lt : a < p := by
  obtain ⟨h,eq⟩ := r.sh.div
  have ⟨ph,lh⟩ := r.sh.small eq
  have pb := r.sh.pb
  have pc := r.sh.pc
  have pos := Nat.mul_pos pb pc
  have bound := Nat.mul_le_mul_right (b*c) (Nat.le_mul_of_pos_right 4 r.pg)
  rw [r.reduced eq] at bound
  by_contra! big
  have le := Nat.mul_le_mul_right h big
  have s := r.sh.bound
  rcases r.w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [one_mul] at bound
    have := add_le_prod r.sh.pa ph
    omega
  · omega

theorem free (hp : p.Prime) : p.Coprime g ∧ p.Coprime a ∧ p.Coprime b ∧ p.Coprime c := by
  have left : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt r.sh.pa r.a_lt)
  suffices h : p.Coprime (g*b*c) by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at h
    exact ⟨h.1.1,left,h.1.2,h.2⟩
  apply hp.coprime_iff_not_dvd.mpr
  rcases r.w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (two_rep hp.pos r.sh r.pg r.eq).not_three
  · obtain ⟨h,eq⟩ := r.sh.div
    have hi := r.reduced eq
    intro dv
    have x := dvd_mul_of_dvd_right dv 4
    rw [show 4*(g*b*c) = 4*g*(b*c) by ring,hi] at x
    exact hp.ne_one (Nat.eq_one_of_dvd_one
      ((Nat.dvd_add_iff_left (dvd_mul_right _ h)).mpr x))

theorem entries (hp : p.Prime) (j : Tower.Column) : p.Coprime ((core g a b c).entry j) := by
  obtain ⟨pg,pa,pb,pc⟩ := r.free hp
  cases j
  · exact (pg.mul_right pb).mul_right pc
  · exact (pg.mul_right pa).mul_right pc
  · exact (pg.mul_right pa).mul_right pb

theorem gcd (hp : p.Prime) :
    Nat.gcd (B*(g*b*c)) (Nat.gcd (A*(g*a*c)) (A*(g*a*b))) = g := by
  obtain ⟨_,pa,pb,pc⟩ := r.free hp
  have ab := r.sh.pairwise
  have ca := ab.1.mul_right ab.2
  have e : (B*(b*c)).Coprime (A*a) := by
    rcases r.w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [one_mul]; exact (pb.mul_right pc).symm.mul_right ca.symm
    · rw [one_mul]; exact pa.mul_left ca.symm
  rw [show A*(g*a*c) = g*(A*a)*c by ring,show A*(g*a*b) = g*(A*a)*b by ring,
    Nat.gcd_mul_left,r.sh.bc.symm.gcd_eq_one,mul_one,
    show B*(g*b*c) = g*(B*(b*c)) by ring,Nat.gcd_mul_left,e.gcd_eq_one,mul_one]

end Data

theorem Data.sign (r : Data p 1 p g a b c) (hm : p%4 = 1) :
    J((g : ℤ) | p) = -1 := by
  obtain ⟨h,eq⟩ := r.sh.div
  have e := r.reduced eq
  have sg := target_sign hm r.sh (.inr ⟨g,by rw [← r.eq]; ring⟩)
  have aux : J((4:ℤ)*g*↑(b*c : ℕ) | p) = J(1 | p) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show 1-4*(g:ℤ)*↑(b*c : ℕ) = -↑(p*h : ℕ) by
      have t : (4:ℤ)*g*↑(b*c : ℕ) = 1+↑(p*h : ℕ) := by exact_mod_cast e
      omega,dvd_neg]
    exact_mod_cast dvd_mul_right p h
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),
    sg,jacobiSym.one_left] at aux
  simp only [one_mul,mul_neg_one] at aux
  omega

/-- For a Type I solution, with its multiple of p written first, this
is the actual gcd of the original three denominators. -/
theorem one_sign (hp : p.Prime) (hm : p%4 = 1) (sol : Represents p (p*x) y z)
    (ny : ¬p ∣ y) (nz : ¬p ∣ z) :
    J((Nat.gcd (p*x) (Nat.gcd y z) : ℤ) | p) = -1 := by
  obtain ⟨g,a,b,c,hg,sh,ex,ey,ez,eq⟩ := one_of_rep hp sol ny nz
  have r : Data p 1 p g a b c := ⟨.inr ⟨rfl,rfl⟩,hg,sh,eq⟩
  have d := r.gcd hp
  rw [one_mul,one_mul] at d
  rw [ex,ey,ez,d]
  exact r.sign hm

theorem one_nonsquare (hp : p.Prime) (hm : p%4 = 1) (sol : Represents p (p*x) y z)
    (ny : ¬p ∣ y) (nz : ¬p ∣ z) :
    ¬IsSquare (Nat.gcd (p*x) (Nat.gcd y z)) := by
  have h := one_sign hp hm sol ny nz
  rintro ⟨v,e⟩
  rw [e,Nat.cast_mul,jacobiSym.mul_left,← pow_two] at h
  have := sq_nonneg J((v : ℤ) | p)
  omega

end ErdosStraus.GcdProfile
