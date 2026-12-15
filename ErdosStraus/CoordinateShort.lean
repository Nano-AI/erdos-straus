module

public import ErdosStraus.CoordinateScaled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A short index in a given representation can be a bounded shift at a
nonmultiple, a small multiple, or a bounded shift at a large multiple.
The same triple is retained when the distinguished denominator changes.
-/
public section
namespace ErdosStraus.Coordinate
variable {p x y z q t u H : ℕ}

@[expose] def Short (p H w : ℕ) : Prop :=
  (∃ a : ℕ, 0 < a ∧ a ≤ H ∧ 4*w = p+a) ∨
  ∃ t : ℕ, 0 < t ∧ w = p*t ∧ (t ≤ H ∨ ∃ v : ℕ, 0 < v ∧ v ≤ H ∧ 4*t = p*v+1)

@[expose] def Simple (p H w : ℕ) : Prop :=
  Nonempty (Rule p w H) ∨ ∃ t : ℕ, w = p*t ∧ Nonempty (Rule p t H)

@[expose] def AtOne (P : ℕ → Prop) (x y z : ℕ) : Prop := P x ∨ P y ∨ P z

theorem Short.simple (lo : 4 ≤ H) (h : Short p H x) : Simple p H x := by
  rcases h with ⟨a,ha,b,e⟩ | ⟨t,ht,rfl,h | ⟨v,hv,b,e⟩⟩
  · exact .inl ⟨⟨1,4,a,by decide,by decide,by omega,lo,by omega,by
      rw [Nat.cast_one,one_mul]; exact_mod_cast e⟩⟩
  · exact .inl ⟨⟨t,1,0,ht,by decide,h,by omega,by omega,by push_cast; ring⟩⟩
  · exact .inr ⟨t,rfl,⟨⟨v,4,1,hv,by decide,b,lo,by omega,by
      rw [mul_comm (v : ℤ)]; exact_mod_cast e⟩⟩⟩

namespace Rule

/-- On or below the boundary slope 1/4 the first shift itself is short. -/
theorem cases (r : Rule p x H) (hs : 4*x = p+q) (hq : 0 < q) :
    Short p H x ∨ Nonempty (Line p x q H) := by
  by_cases a : r.E < 4*r.C
  · exact .inr ⟨⟨r.C,r.E,4*r.C-r.E,r.D,r.denom,by omega,r.csmall,r.esmall,r.dsmall,
      by omega,hs,r.fit⟩⟩
  left
  have f : (r.C : ℤ)*q ≤ r.D := by
    have e := r.fit
    have s : 4*(x : ℤ) = p+(q : ℤ) := by exact_mod_cast hs
    have b : 4*(r.C : ℤ)*x ≤ (r.E : ℤ)*x := by
      exact_mod_cast Nat.mul_le_mul_right x (le_of_not_gt a)
    rw [mul_comm 4,mul_assoc,s,mul_add] at b
    omega
  exact .inl ⟨q,hq,by
    have g : (q : ℤ) ≤ (r.C : ℤ)*q :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast r.num)
    have := r.dsmall
    omega,hs⟩

end Rule

namespace Represents
variable (h : Represents p x y z)
include h

theorem shift_exists (hp : p.Prime) : ∃ q : ℕ, 0 < q ∧ 4*x = p+q := by
  have hi := h.occurs.lower hp.pos
  exact ⟨4*x-p,by omega,by omega⟩

end Represents

private theorem pair_short (hp : p.Prime) (big : 300*H^5 < p)
    (s : Pair p x q) (r : Line p x q H) (hx : 0 < x) (hz : 0 < z) (e : s.Z = z) :
    Short p H (p*z) := by
  obtain ⟨d,hd,rd,_,_,Z⟩ := s.rigid r hx big
  have dx : r.E*x = r.C*p+d := by
    have f := r.fit
    rw [rd] at f
    exact_mod_cast f
  rw [e,dx] at Z
  have small : d ≤ H := by have := r.dsmall; omega
  have cp := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd
    (show d < p by have := Rule.height_lt big; omega))).symm
  have dv : d ∣ r.C := by
    apply cp.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_left (dvd_refl d)).mpr
    rw [← Z,mul_comm 4]
    exact Nat.dvd_mul_right_of_dvd (dvd_mul_right _ _) _
  obtain ⟨v,hv⟩ := dv
  have vp := Nat.pos_of_mul_pos_left (show 0 < d*v by
    rw [← hv]; have := r.away; have := r.slope; omega)
  refine .inr ⟨z,hz,rfl,.inr ⟨v,vp,(Nat.le_mul_of_pos_left v hd).trans (hv ▸ r.csmall),?_⟩⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  calc
    _ = 4*d*z := by ring
    _ = _ := by rw [Z,hv]; ring

private theorem double_short (hp : p.Prime) (big : 300*H^5 < p)
    (h : Represents p x (p*t) (p*u)) (r : Line p x q H) (le : t ≤ u) :
    Short p H (p*t) := by
  obtain ⟨s⟩ := Double.exists_of_rep hp h r.shift
  have e := (s.rigid r le big).1
  exact .inr ⟨t,s.ht,rfl,.inl
    ((Nat.le_mul_of_pos_left _ r.away).trans (e.le.trans r.csmall))⟩

private theorem other_short (hp : p.Prime) (hm : p%4 = 1) (big : 300*H^5 < p)
    (h : Represents p x y (p*t)) (nx : ¬ p ∣ x) (r : Line p x q H) :
    Short p H y ∨ Short p H (p*t) := by
  by_cases ny : p ∣ y
  · obtain ⟨u,rfl⟩ := ny
    rcases le_total t u with le | le
    · exact .inr (double_short hp big h.flip r le)
    · exact .inl (double_short hp big h r le)
  · obtain ⟨s,_,st⟩ := build_pair hp hm h.1 h.2.1 nx ny r.shift h.2.2.2
    exact .inr (pair_short hp big s r h.1 (Nat.pos_of_mul_pos_left h.2.2.1) st)

private theorem scaled_short (hp : p.Prime) (big : 300*H^5 < p)
    (h : Represents p (p*t) y z) (r : Rule p t H) :
    AtOne (Short p H) (p*t) y z := by
  have ht := Nat.pos_of_mul_pos_left h.1
  have dbl {w a : ℕ} (f : Represents p w (p*t) (p*a)) :
      Short p H w ∨ Short p H (p*a) := by
    obtain ⟨q,hq,hs⟩ := f.shift_exists hp
    obtain ⟨s⟩ := Double.exists_of_rep hp f hs
    rcases s.scaled r big with b | b
    · exact .inl (.inl ⟨q,hq,b,hs⟩)
    · exact .inr (.inr ⟨a,s.hu,rfl,.inl b⟩)
  by_cases dy : p ∣ y
  · obtain ⟨a,rfl⟩ := dy
    exact .inr (dbl h.rotate.rotate).symm
  by_cases dz : p ∣ z
  · obtain ⟨a,rfl⟩ := dz
    exact .inr (dbl h.swap)
  obtain ⟨v,hv,e,_⟩ := largest_shift hp dy dz ht h.rotate.2.2.2
  exact .inl (.inr ⟨t,ht,rfl,.inr ⟨v,hv,r.last ht big e,e⟩⟩)

theorem simple_short (hp : p.Prime) (hm : p%4 = 1) (big : 300*H^5 < p)
    (h : Represents p x y z) (rule : Simple p H x) : AtOne (Short p H) x y z := by
  rcases rule with u | ⟨t,rfl,⟨r⟩⟩
  · obtain ⟨r⟩ := u
    by_cases nx : p ∣ x
    · obtain ⟨t,rfl⟩ := nx
      exact .inl (.inr ⟨t,Nat.pos_of_mul_pos_left h.1,rfl,.inl (r.constant big)⟩)
    obtain ⟨q,hq,hs⟩ := h.shift_exists hp
    rcases r.cases hs hq with early | later
    · exact .inl early
    obtain ⟨line⟩ := later
    rcases (h.some_multiple hp hm).resolve_left nx with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact .inr (other_short hp hm big h.flip nx line).symm
    · exact .inr (other_short hp hm big h nx line)
  · exact scaled_short hp big h r

/-- The two sets of prescriptions pick out exactly the same *triples*.
The qualifying entry of a triple is allowed to change. -/
theorem simple_iff_short (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (big : 300*H^5 < p) (h : Represents p x y z) :
    AtOne (Simple p H) x y z ↔ AtOne (Short p H) x y z := by
  constructor
  · rintro (hx|hy|hz)
    · exact simple_short hp hm big h hx
    · rcases simple_short hp hm big h.swap hy with a|b|c
      · exact .inr (.inl a)
      · exact .inl b
      · exact .inr (.inr c)
    · rcases simple_short hp hm big h.rotate.rotate hz with a|b|c
      · exact .inr (.inr a)
      · exact .inl b
      · exact .inr (.inl c)
  · rintro (hx|hy|hz)
    · exact .inl (hx.simple lo)
    · exact .inr (.inl (hy.simple lo))
    · exact .inr (.inr (hz.simple lo))

end ErdosStraus.Coordinate
