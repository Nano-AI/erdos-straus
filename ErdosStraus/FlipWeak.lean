module

public import ErdosStraus.FlipSharp
import Mathlib.Tactic.Ring

/-!
The weaker obstruction asks only that the second quotient be integral.
One test still has to meet the target multiple of four. The same sharp
bound at m=1 applies to either orientation.
-/
public section
namespace ErdosStraus.Flip
open Placement
variable {p a b c s A B : ℕ}

structure Weak (p a b s : ℕ) : Prop extends Hit 1 p a b s where
  target : 4*a*b ∣ s+1 ∨ 4*a*b ∣ s+p

@[expose] def WeakExists (p : ℕ) : Prop := ∃ a b s, Weak p a b s

theorem Hit.weak (r : Hit 4 p a b s) : Weak p a b s := by
  have le : 1*a*b ∣ 4*a*b := by rw [one_mul,mul_assoc 4]; exact dvd_mul_left _ _
  exact ⟨⟨by decide,r.pa,r.pb,r.ab,r.div,dvd_trans le r.two,dvd_trans le r.one⟩,.inl r.two⟩

theorem Weak.bound (r : Weak p a b s) (hp : 1 < p) :
    ∃ d, 0 < d ∧ p = 1+a*b*d ∧ a*b ≤ (d+2)*(d+3) := by
  obtain ⟨d,pd,e⟩ := r.modulus hp
  have hi := (r.sharp hp e).1
  rw [one_mul] at e
  rw [one_pow,one_mul,show d+2+1 = d+3 by omega] at hi
  exact ⟨d,pd,e,hi⟩

theorem WeakExists.of_plus (h : ∃ z : ℕ, z ∣ p+1 ∧ z%4 = 3) : WeakExists p := by
  obtain ⟨z,d,r⟩ := h
  have dd : z ∣ p*1+1 := by rwa [mul_one]
  exact ⟨1,1,z,⟨by decide,by decide,by decide,by decide,dd,one_dvd _,one_dvd _⟩,
    .inl (by omega)⟩

@[expose] def Weights (p A B : ℕ) : Prop := (A=p ∧ B=1) ∨ (A=1 ∧ B=p)

theorem Weights.symm (w : Weights p A B) : Weights p B A := by
  rcases w with ⟨e,g⟩ | ⟨e,g⟩
  · exact .inr ⟨g,e⟩
  · exact .inl ⟨g,e⟩

private theorem from_sum (hp : 0 < p) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (ab : a.Coprime b) (diff : a*b ∣ p-1) (w : B=1 ∨ B=p)
    (h : 4*a*b*c ∣ p*a+b+B*c) : WeakExists p := by
  have dc := (Nat.dvd_add_iff_left (dvd_mul_left c B)).mpr
    (dvd_trans (dvd_mul_left c (4*a*b)) h)
  obtain ⟨s,es⟩ := dc
  rw [mul_comm c] at es
  rw [es,← add_mul,Nat.mul_dvd_mul_iff_right pc] at h
  have e : a*b ∣ s+B := dvd_trans (by rw [mul_assoc 4]; exact dvd_mul_left _ _) h
  have both : a*b ∣ s+p ↔ a*b ∣ s+1 := by
    rw [show s+p = s+1+(p-1) by omega,← Nat.dvd_add_iff_left diff]
  refine ⟨a,b,s,⟨by decide,pa,pb,ab,⟨c,es⟩,?_,?_⟩,?_⟩
  · rw [one_mul]; rcases w with rfl | rfl
    · exact e
    · exact both.mp e
  · rw [one_mul]; rcases w with rfl | rfl
    · exact both.mpr e
    · exact e
  · rcases w with rfl | rfl
    · exact .inl h
    · exact .inr h

theorem from_diff (hp : 0 < p) (sh : Shape a b c) (w : Weights p A B)
    (hit : Placement.Hit 4 A B a b c) (diff : a*b ∣ p-1) : WeakExists p := by
  unfold Placement.Hit at hit
  rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine from_sum hp sh.pa sh.pb sh.pc sh.pairwise.1 diff (.inl rfl) ?_
    rwa [one_mul,add_assoc,← one_mul (b+c)]
  · rw [mul_comm] at diff
    refine from_sum hp sh.pb sh.pa sh.pc sh.pairwise.1.symm diff (.inr rfl) ?_
    rw [mul_right_comm 4,show B*b+a+B*c = 1*a+B*(b+c) by ring]
    exact hit

end ErdosStraus.Flip
