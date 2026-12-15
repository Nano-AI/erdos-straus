module

public import ErdosStraus.FlipWeak
import Mathlib.Tactic.Ring

/-!
Rigidity concerns six labelled coefficient vectors. At a given target
there is one complement, two changes of distinguished position of the
same type, and two single changes of coefficient that change type.
-/
public section
namespace ErdosStraus.Flip
open Placement
variable {p a b c s A B : ℕ}

@[expose] def Rigid (p : ℕ) : Prop :=
  ∀ a b c A B, Shape a b c → Weights p A B → Placement.Hit 4 A B a b c →
    ¬Placement.Hit 1 B A a b c ∧ ¬Placement.Hit 1 A B b a c ∧
    ¬Placement.Hit 1 B A b a c ∧ ¬Placement.Hit 1 A B c a b ∧ ¬Placement.Hit 1 B A c a b

private theorem cancel_weight {x n : ℕ} (w : Weights p A B) (co : n.Coprime x)
    (r : A*x ≡ B*x [MOD n]) : n ∣ p-1 := by
  have h := r.cancel_right_of_coprime co.gcd_eq_one
  rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.symm.dvd'
  · exact h.dvd'

private theorem same_label (w : Weights p A B) (co : a.Coprime b)
    (left : a ∣ A*a+B*(b+c)) (right : a ∣ A*b+B*(a+c)) : a ∣ p-1 := by
  have x := (Nat.dvd_add_iff_right (dvd_mul_left a A)).mpr left
  rw [mul_add] at x
  rw [mul_add,add_comm (B*a),← add_assoc] at right
  have y := (Nat.dvd_add_iff_left (dvd_mul_left a B)).mpr right
  exact cancel_weight w co (Nat.ModEq.add_right_cancel' (B*c)
    (y.modEq_zero_nat.trans x.zero_modEq_nat))

theorem same_diff (sh : Shape a b c) (w : Weights p A B)
    (h : a*b*c ∣ A*a+B*(b+c)) (g : a*b*c ∣ A*b+B*(a+c)) : a*b ∣ p-1 := by
  have da : a ∣ a*b*c := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have db : b ∣ a*b*c := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact sh.pairwise.1.mul_dvd_of_dvd_of_dvd
    (same_label w sh.pairwise.1 (dvd_trans da h) (dvd_trans da g))
    (same_label w sh.pairwise.1.symm (dvd_trans db g) (dvd_trans db h))

theorem opposite_diff (sh : Shape a b c) (w : Weights p A B)
    (h : a*b*c ∣ A*a+B*(b+c)) (g : a*b*c ∣ B*b+A*(a+c)) : a*b ∣ p-1 := by
  rw [mul_add,← add_assoc] at h
  rw [mul_add,← add_assoc,add_comm (B*b)] at g
  have co := sh.pairwise.2.mul_left sh.bc
  have r := g.modEq_zero_nat.trans h.zero_modEq_nat
  exact cancel_weight w co ((Nat.ModEq.add_left_cancel' _ r).of_dvd (dvd_mul_right _ _))

private theorem no_move (hp : 0 < p) (no : ¬WeakExists p) (sh : Shape a b c)
    (w : Weights p A B) (h : Placement.Hit 4 A B a b c) :
    ¬Placement.Hit 1 A B b a c ∧ ¬Placement.Hit 1 B A b a c := by
  have base : a*b*c ∣ A*a+B*(b+c) := by
    unfold Placement.Hit at h
    exact dvd_trans (by rw [show 4*a*b*c = 4*(a*b*c) by ring]; exact dvd_mul_left _ _) h
  constructor
  · intro alt
    unfold Placement.Hit at alt
    rw [one_mul,mul_comm b a] at alt
    exact no (from_diff hp sh w h (same_diff sh w base alt))
  · intro alt
    unfold Placement.Hit at alt
    rw [one_mul,mul_comm b a] at alt
    exact no (from_diff hp sh w h (opposite_diff sh w base alt))

theorem rigid (hm : p%4 = 1) (no : ¬WeakExists p) : Rigid p := by
  intro a b c A B sh w h
  have hp : 0 < p := by omega
  have sh' : Shape a c b := ⟨sh.pa,sh.pc,sh.pb,sh.bc.symm,by rw [add_comm]; exact sh.div⟩
  have h' : Placement.Hit 4 A B a c b := by
    unfold Placement.Hit
    rw [mul_right_comm (4*a) c b,add_comm c b]
    exact h
  have t := no_move hp no sh w h
  refine ⟨?_,t.1,t.2,no_move hp no sh' w h'⟩
  intro alt
  apply no
  apply WeakExists.of_plus
  apply (integral_complement_iff hm).mp
  refine ⟨a,b,c,sh,?_⟩
  rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨h,alt⟩
  · exact .inr ⟨h,alt⟩

theorem Weak.not_rigid (f : Weak p a b s) (hp : 1 < p) : ¬Rigid p := by
  intro all
  obtain ⟨c,ec⟩ := f.div
  obtain ⟨sh,sh',left,right⟩ := f.targets hp ec
  rcases f.target with h | h
  · have two : Placement.Hit 4 p 1 a b c := by
      unfold Placement.Hit
      rw [one_mul,← add_assoc,ec,show s*c+c = (s+1)*c by ring]
      exact Nat.mul_dvd_mul h (dvd_refl _)
    exact (all a b c p 1 sh (.inl ⟨rfl,rfl⟩) two).2.2.1 right
  · have one : Placement.Hit 4 1 p b a c := by
      unfold Placement.Hit
      rw [show 1*b+p*(a+c) = p*a+b+p*c by ring,ec,← add_mul,mul_right_comm 4 b a]
      exact Nat.mul_dvd_mul h (dvd_refl _)
    exact (all b a c 1 p sh' (.inr ⟨rfl,rfl⟩) one).2.2.1 left

theorem rigid_iff (hp : 1 < p) (hm : p%4 = 1) : Rigid p ↔ ¬WeakExists p := by
  refine ⟨?_,rigid hm⟩
  rintro all ⟨_,_,_,f⟩
  exact f.not_rigid hp all

end ErdosStraus.Flip
