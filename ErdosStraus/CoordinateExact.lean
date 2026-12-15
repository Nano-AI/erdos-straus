module

public import ErdosStraus.CoordinateQuadratic
public import ErdosStraus.CoordinateSign
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-!
At primes with large least quadratic nonresidue, the bounded-height
coordinate is forced *itself* to be a first or last shift. The hypotheses
are uniform over the triple and the choice of rational polynomial.
-/
public section
namespace ErdosStraus.Coordinate
open scoped NumberTheorySymbols
variable {H p x y z t u q : ℕ}

/-- The two remaining families of denominators. -/
@[expose] def Outer (p H x : ℕ) : Prop :=
  (∃ a : ℕ, 0 < a ∧ a ≤ H ∧ 4*x = p+a) ∨
  ∃ t v : ℕ, 0 < v ∧ v ≤ H ∧ x = p*t ∧ 4*t = p*v+1

/-- A bound on the least positive quadratic nonresidue. -/
@[expose] def Residues (p H : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ 4*H → J((a : ℤ) | p) = 1

theorem Outer.short (e : Outer p H x) : Short p H x := by
  rcases e with l | ⟨t,v,hv,b,rfl,f⟩
  · exact .inl l
  · exact .inr ⟨t,by omega,rfl,.inr ⟨v,hv,b,f⟩⟩

theorem shift_sign (hm : p%4 = 1) (hs : 4*x = p+q) :
    J((q : ℤ) | p) = J((x : ℤ) | p) := by
  rw [← sign_add (b := q) (dvd_refl p),← hs,Nat.cast_mul,Nat.cast_ofNat,
      jacobiSym.mul_left,jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),one_mul]

theorem Pair.sign_xy (s : Pair p x q) (hm : p%4 = 1) (hs : 4*x = p+q) :
    J((x : ℤ) | p) * J((s.y : ℤ) | p) = -1 := by
  have g := sign_add (b := s.l) (dvd_mul_right p x)
  rwa [← s.cross,Nat.cast_mul,jacobiSym.mul_left,shift_sign hm hs,s.sign] at g

namespace Residues
variable (res : Residues p H)
include res

theorem positive {E : ℕ} {D K : ℤ} (hm : p%4 = 1) (he : 0 < E) (b : E ≤ H)
    (d : D ≠ 0) (small : D.natAbs ≤ 4*H) (fit : (E : ℤ)*x = K*p+D) :
    J((x : ℤ) | p) = 1 := by
  have j : J((E : ℤ)*x | p) = J(D | p) := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [fit,add_sub_cancel_right]
    exact dvd_mul_left _ _
  rw [jacobiSym.mul_left,res _ he (by omega),one_mul] at j
  have a := res _ (Int.natAbs_pos.mpr d) small
  by_cases pos : 0 ≤ D
  · rw [show (D.natAbs : ℤ) = D by omega] at a
    exact j.trans a
  rw [show (D.natAbs : ℤ) = -D by omega,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four hm,one_mul] at a
  exact j.trans a

theorem nonmultiple_positive (hp : p.Prime) (hm : p%4 = 1) (nx : ¬p ∣ x)
    (rule : Quadratic p H x) : J((x : ℤ) | p) = 1 := by
  obtain ⟨E,F,C,D,he,be,_,_,bd,eq⟩ := rule
  have d : D ≠ 0 := by
    intro zero
    have dv : (p : ℤ) ∣ E*(x : ℤ) := by
      refine ⟨F*p+C,?_⟩
      rw [eq,zero]; ring
    have u : p ∣ E := (hp.dvd_mul.mp (by exact_mod_cast dv : p ∣ E*x)).resolve_right nx
    have jp := res p hp.pos (by have := Nat.le_of_dvd he u; omega)
    rw [jacobiSym.mod_left (p : ℤ),Int.emod_self,jacobiSym.zero_left hp.one_lt] at jp
    contradiction
  exact res.positive (K := F*p+C) hm he be d (by omega) (by rw [eq]; ring)

theorem no_small_multiple (hp : p.Prime) (hm : p%4 = 1)
    (o : Occurs p (p*t)) (b : t ≤ H) : False := by
  have ht := Nat.pos_of_mul_pos_left o.1
  have j := res (4*t-1) (by omega) (by omega)
  rcases multiple hp hm o with d | n
  · have jp := res p hp.pos (by
      have := Nat.le_of_dvd (by omega : 0 < 4*t-1) d
      omega)
    rw [jacobiSym.mod_left (p : ℤ),Int.emod_self,jacobiSym.zero_left hp.one_lt] at jp
    contradiction
  · omega

private theorem no_affine_pair (big : 300*H^5 < p) (hx : 0 < x)
    (jx : J((x : ℤ) | p) = 1) (s : Pair p x q) (r : Line p x q H) : False := by
  obtain ⟨d,hd,f,_,e,_⟩ := s.rigid r hx big
  have g := congrArg (fun a : ℕ => J((a : ℤ) | p)) e
  have hh := r.denom.trans_le r.esmall
  simp only [Nat.cast_mul,jacobiSym.mul_left,s.sign,jx,
    res r.A r.away (by have := r.csmall; have := r.slope; omega),
    res d hd (by have := r.dsmall; omega),res 4 (by decide) (by omega)] at g
  omega

private theorem no_affine_double (hp : p.Prime) (hm : p%4 = 1) (big : 300*H^5 < p)
    (h : Represents p x (p*t) (p*u)) (r : Line p x q H) (le : t ≤ u) : False := by
  obtain ⟨s⟩ := Double.exists_of_rep hp h r.shift
  have b := (s.rigid r le big).1
  exact res.no_small_multiple hp hm h.swap.occurs
    ((Nat.le_mul_of_pos_left _ r.away).trans (b.le.trans r.csmall))

private theorem no_affine (hp : p.Prime) (hm : p%4 = 1) (big : 300*H^5 < p)
    (h : Represents p x y (p*t)) (nx : ¬p ∣ x) (jx : J((x : ℤ) | p) = 1)
    (r : Line p x q H) : False := by
  by_cases ny : p ∣ y
  · obtain ⟨u,rfl⟩ := ny
    rcases le_total u t with e | e
    · exact res.no_affine_double hp hm big h r e
    · exact res.no_affine_double hp hm big h.flip r e
  obtain ⟨s,_,_⟩ := build_pair hp hm h.1 h.2.1 nx ny r.shift h.2.2.2
  exact res.no_affine_pair big h.1 jx s r

private theorem no_scaled (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H) (big : 300*H^5 < p)
    (h : Represents p x (p*t) (p*u)) (r : Rule p t H) : False := by
  obtain ⟨q,_,hs⟩ := h.shift_exists hp
  obtain ⟨s⟩ := Double.exists_of_rep hp h hs
  have rp := (s.scaled_strong r big).2 lo
  have rb : r.R.natAbs ≤ 4*H := by
    have b := r.dsmall
    have e : r.R=4*r.D-r.E := by rfl
    omega
  have j := res.positive hm r.denom r.esmall rp.ne' rb (r.q_eq s.ht)
  have neg := split_hit_nonresidue hm s.ht ((two_multiples_iff_split hp s.ht).mp
    ⟨x,u,h.1,s.hu,(fractions_iff hp.pos h.1 h.2.1 h.2.2.1).mpr h.2.2.2⟩)
  omega

theorem no_large (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (h : Represents p x y (p*t)) (nx : ¬p ∣ x) (jx : J((x : ℤ) | p) = 1)
    (px : p < x) (size : p^2 ≤ 2*H*x) : False := by
  obtain ⟨a,ha,b,eq⟩ := large_shift hp hm lo h nx px size
  have jy := (shift_sign hm eq).symm.trans (res a ha (by omega))
  have ny : ¬ p ∣ y := by
    rintro ⟨w,rfl⟩
    rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mod_left (p : ℤ),
        Int.emod_self,jacobiSym.zero_left hp.one_lt,zero_mul] at jy
    contradiction
  obtain ⟨q,_,hs⟩ := h.shift_exists hp
  obtain ⟨s,sy,_⟩ := build_pair hp hm h.1 h.2.1 nx ny hs h.2.2.2
  have bad := s.sign_xy hm hs
  rw [jx,sy,jy,one_mul] at bad
  contradiction

/-- Under a least-nonresidue restriction the marked entry cannot change.
No ordering on the other two entries is needed. -/
theorem quadratic_iff_outer (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (big : 300*H^5 < p) (o : Occurs p x) : Quadratic p H x ↔ Outer p H x := by
  refine ⟨fun rule => ?_,fun e => e.short.quadratic lo⟩
  have cases := quadratic_cases hp big o rule
  obtain ⟨hx,y,z,hy,hz,eq⟩ := o
  have h : Represents p x y z := ⟨hx,hy,hz,eq⟩
  rcases cases with (rule0 | ⟨t,rfl,⟨r⟩⟩) | ⟨nx,px,b⟩
  · obtain ⟨r⟩ := rule0
    by_cases nx : p ∣ x
    · obtain ⟨t,rfl⟩ := nx
      exact (res.no_small_multiple hp hm h.occurs (r.constant big)).elim
    obtain ⟨q,hq,hs⟩ := h.shift_exists hp
    rcases r.cases hs hq with (e | ⟨t,_,d,_⟩) | ⟨line⟩
    · exact .inl e
    · exact (nx ⟨t,d⟩).elim
    obtain ⟨line⟩ := line
    have jx := res.nonmultiple_positive hp hm nx rule
    rcases (h.some_multiple hp hm).resolve_left nx with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact (res.no_affine hp hm big h.flip nx jx line).elim
    · exact (res.no_affine hp hm big h nx jx line).elim
  · by_cases dy : p ∣ y
    · obtain ⟨u,rfl⟩ := dy
      exact (res.no_scaled hp hm lo big h.rotate.rotate r).elim
    by_cases dz : p ∣ z
    · obtain ⟨u,rfl⟩ := dz
      exact (res.no_scaled hp hm lo big h.swap r).elim
    have ht := Nat.pos_of_mul_pos_left hx
    obtain ⟨v,hv,e,_⟩ := largest_shift hp dy dz ht h.rotate.2.2.2
    exact .inr ⟨t,v,hv,r.last ht big e,rfl,e⟩
  · have jx := res.nonmultiple_positive hp hm nx rule
    rcases (h.some_multiple hp hm).resolve_left nx with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact (res.no_large hp hm lo h.flip nx jx px b).elim
    · exact (res.no_large hp hm lo h nx jx px b).elim

end Residues
end ErdosStraus.Coordinate
