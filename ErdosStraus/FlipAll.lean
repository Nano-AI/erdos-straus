module

public import ErdosStraus.FlipRigid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Eliminate the shape assumption at prime inputs. An arbitrary target
has gcd(b,c) dividing a. Dividing all labels by this gcd preserves
every integral quotient and every target, multiplying the quotient
by the square of the gcd. No alternative can first appear at a
nonprimitive triple.
-/
public section
namespace ErdosStraus.Flip
open Placement
variable {p m a b c A B g : ℕ}

@[expose] def AllRigid (p : ℕ) : Prop :=
  ∀ a b c A B, 0 < a → 0 < b → 0 < c → Weights p A B → Placement.Hit 4 A B a b c →
    ¬Placement.Hit 1 B A a b c ∧ ¬Placement.Hit 1 A B b a c ∧
    ¬Placement.Hit 1 B A b a c ∧ ¬Placement.Hit 1 A B c a b ∧ ¬Placement.Hit 1 B A c a b

theorem shrink (pg : 0 < g) (h : Placement.Hit m A B (a*g) (b*g) (c*g)) :
    Placement.Hit m A B a b c := by
  obtain ⟨q,eq⟩ := h
  refine ⟨g^2*q, Nat.eq_of_mul_eq_mul_right pg ?_⟩
  calc
    _ = A*(a*g)+B*(b*g+c*g) := by ring
    _ = _ := by rw [eq]; ring

theorem target_divisors (hp : p.Prime) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (w : Weights p A B) (h : Placement.Hit 4 A B a b c) :
    a ∣ b+c ∧ b.gcd c ∣ a := by
  have hA : 0 < A := by rcases w with ⟨rfl,_⟩|⟨rfl,_⟩; exact hp.pos; decide
  have big : 4*a*b*c ≤ A*a+B*(b+c) :=
    Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos hA pa) _) h
  have no : ¬(A ≤ b ∧ B ≤ a) := by
    rintro ⟨ea,eb⟩
    have x : A*a ≤ a*b*c := by
      rw [mul_comm A]; exact (Nat.mul_le_mul_left _ ea).trans (Nat.le_mul_of_pos_right _ pc)
    have y := (Nat.mul_le_mul_right b eb).trans (Nat.le_mul_of_pos_right _ pc)
    have z : B*c ≤ a*b*c := Nat.mul_le_mul_right c (eb.trans (Nat.le_mul_of_pos_right _ pb))
    have pos : 0 < a*b*c := by positivity
    rw [mul_add,show 4*a*b*c = 4*(a*b*c) by ring] at big
    omega
  have cp : a.Coprime B ∧ b.Coprime A := by
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Nat.coprime_one_right _,(hp.coprime_iff_not_dvd.mpr
        (fun d => no ⟨Nat.le_of_dvd pb d,pa⟩)).symm⟩
    · exact ⟨(hp.coprime_iff_not_dvd.mpr
        (fun d => no ⟨pb,Nat.le_of_dvd pa d⟩)).symm,Nat.coprime_one_right _⟩
  have ga := Nat.gcd_dvd_left b c
  have gc := Nat.gcd_dvd_right b c
  have co := Nat.Coprime.coprime_dvd_left ga cp.2
  constructor
  · apply cp.1.dvd_mul_left.mp
    apply (Nat.dvd_add_iff_right (dvd_mul_left a A)).mpr
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) h
  · apply co.dvd_mul_left.mp
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_add ga gc) B)).mpr
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ga _) _) h

theorem Rigid.all (rig : Rigid p) (hp : p.Prime) : AllRigid p := by
  intro a b c A B pa pb pc w h
  have ⟨div,dv⟩ := target_divisors hp pa pb pc w h
  obtain ⟨y,z,co,ey,ez⟩ := Nat.exists_coprime b c
  let g := b.gcd c
  have pg : 0 < g := Nat.gcd_pos_of_pos_left c pb
  obtain ⟨x,ex⟩ := dv
  rw [mul_comm] at ex
  change a = x*g at ex
  change b = y*g at ey
  change c = z*g at ez
  rw [ex,ey,ez,← add_mul,Nat.mul_dvd_mul_iff_right pg] at div
  rw [ex] at pa
  rw [ey] at pb
  rw [ez] at pc
  have sh : Shape x y z := ⟨Nat.pos_of_mul_pos_right pa,Nat.pos_of_mul_pos_right pb,
    Nat.pos_of_mul_pos_right pc,co,div⟩
  rw [ex,ey,ez] at h ⊢
  obtain ⟨h1,h2,h3,h4,h5⟩ := rig _ _ _ _ _ sh w (shrink pg h)
  exact ⟨fun e => h1 (shrink pg e),fun e => h2 (shrink pg e),fun e => h3 (shrink pg e),
    fun e => h4 (shrink pg e),fun e => h5 (shrink pg e)⟩

theorem all_iff (hp : p.Prime) (hm : p%4 = 1) : AllRigid p ↔ ¬WeakExists p := by
  rw [← rigid_iff hp.one_lt hm]
  exact ⟨fun h a b c A B sh => h a b c A B sh.pa sh.pb sh.pc,fun r => r.all hp⟩

end ErdosStraus.Flip
