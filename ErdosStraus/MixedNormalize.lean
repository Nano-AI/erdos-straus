module

public import ErdosStraus.MixedCount
public import ErdosStraus.PlacementSign

/-!
Attach a mixed row to any product shared by the two placements,
except when the classical p+1 divisor test already succeeds.
-/
public section
namespace ErdosStraus.Mixed
open Placement
open scoped NumberTheorySymbols
variable {p t h k b c d e L : ℕ}

/-- The two factorizations may have different unordered factors. -/
@[expose] def Shared (p t : ℕ) : Prop :=
  ∃ b c d e h k : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    b.Coprime c ∧ d.Coprime e ∧ b*c = t ∧ d*e = t ∧
    h ∣ b+c ∧ k ∣ d+e ∧ 4*t ∣ p+h ∧ 4*t ∣ 1+p*k

theorem Shared.sign (x : Shared p t) (hm : p%4 = 1) : J((t : ℤ) | p) = -1 := by
  obtain ⟨b,c,_,_,h,_,hb,hc,_,_,co,_,rfl,_,dh,_,two,_⟩ := x
  exact divisor_sign hm hb hc co dh (.inl two)

theorem Shared.size (x : Shared p t) : 0 < t ∧ 3*t ≤ p+1 := by
  obtain ⟨b,c,_,_,h,_,hb,hc,_,_,co,_,rfl,_,dh,_,two,_⟩ := x
  have s : Shape 1 b c := ⟨by decide,hb,hc,co,one_dvd _⟩
  have ph := Nat.pos_of_dvd_of_pos dh (add_pos hb hc)
  have le := (Nat.le_of_dvd (add_pos hb hc) dh).trans s.bound
  have u := Nat.le_of_dvd (Nat.add_pos_right p ph) two
  exact ⟨Nat.mul_pos hb hc,by omega⟩

theorem relation (hm : p%4 = 1) (ph : 0 < h) (pk : 0 < k)
    (two : 4*t ∣ p+h) (one : 4*t ∣ 1+p*k) :
    ∃ L, 4 ≤ L ∧ 4 ∣ L ∧ h*k = 1+L*t := by
  have d : 4 ∣ p+h := dvd_trans (dvd_mul_right _ _) two
  have gt := (Nat.mul_le_mul_right k (show 3 ≤ h by omega))
  have eq : (p+h)*k = 1+p*k+(h*k-1) := by rw [add_mul]; omega
  have dv : 4*t ∣ h*k-1 :=
    (Nat.dvd_add_iff_right one).mpr (eq ▸ dvd_mul_of_dvd_left two k)
  obtain ⟨j,hj⟩ := dv
  have pj := Nat.pos_of_mul_pos_left (show 0 < 4*t*j by rw [← hj]; omega)
  exact ⟨4*j,by omega,dvd_mul_right _ _,by rw [mul_right_comm 4 j t,← hj]; omega⟩

private theorem order (pb : 0 < b) (pc : 0 < c) (co : b.Coprime c) (div : h ∣ b+c) :
    ∃ a x y : ℕ, Shape a x y ∧ x ≤ y ∧ x*y = b*c ∧ x+y = a*h := by
  obtain ⟨a,ea⟩ := div
  rw [mul_comm h a] at ea
  have pa := Nat.pos_of_mul_pos_right (show 0 < a*h by rw [← ea]; omega)
  rcases le_total b c with le | le
  · exact ⟨a,b,c,⟨pa,pb,pc,co,⟨h,ea⟩⟩,le,rfl,ea⟩
  · rw [add_comm] at ea
    exact ⟨a,c,b,⟨pa,pc,pb,co.symm,⟨h,ea⟩⟩,le,mul_comm _ _,ea⟩

/-- For a prime missed by the p+1 test this gives at most two
progressions per row, according to which factorization came first. -/
theorem normalize (hm : p%4 = 1) (x : Shared p t) :
    (∃ z : ℕ, z ∣ p+1 ∧ z%4 = 3) ∨
    ∃ r : Row, r.t = t ∧ 4 ∣ r.L ∧ (4*t ∣ p+r.h ∨ 4*t ∣ p+r.k) := by
  obtain ⟨b,c,d,e,h,k,pb,pc,pd,pe,bc,de,bt,dt,dh,dk,two,one⟩ := x
  obtain ⟨L,hl,dl,rel⟩ := relation hm (Nat.pos_of_dvd_of_pos dh (add_pos pb pc))
    (Nat.pos_of_dvd_of_pos dk (add_pos pd pe)) two one
  obtain ⟨a,v,w,S,le,eq,ea⟩ := order pb pc bc dh
  obtain ⟨f,y,z,T,ge,eq',ef⟩ := order pd pe de dk
  have u := eq.trans bt
  have u' := eq'.trans dt
  have agree := u.trans u'.symm
  rcases lt_trichotomy v y with lt | same | gt
  · have r : h*k = 1+L*(v*w) := by rwa [u]
    exact .inr ⟨⟨v,w,y,z,a,f,h,k,L,S,T,le,ge,lt,agree,ea,ef,hl,r⟩,u,dl,.inl two⟩
  · subst y
    obtain rfl := Nat.eq_of_mul_eq_mul_left S.pb agree
    refine .inl ((both_four hm).mp ⟨a,f,v,w,S,T,?_,?_⟩)
    · rwa [hit_iff S.pa ea,one_mul,u]
    · rwa [hit_iff T.pa ef,u]
  · have r : k*h = 1+L*(y*z) := by rwa [mul_comm k,u']
    exact .inr ⟨⟨y,z,v,w,f,a,k,h,L,T,S,ge,le,gt,agree.symm,ef,ea,hl,r⟩,u',dl,.inr two⟩

private theorem reciprocal (dl : 4 ∣ L) (rel : h*k = 1+L*t)
    (hit : 4*t ∣ p+h) : 4*t ∣ 1+p*k := by
  have dv := Nat.mul_dvd_mul dl (dvd_refl t)
  apply (Nat.dvd_add_iff_left dv).mpr
  rw [show 1+p*k+L*t = (p+h)*k by rw [add_mul,rel]; ring]
  exact dvd_mul_of_dvd_left hit _

theorem Row.shared (r : Row) (dl : 4 ∣ r.L)
    (hit : 4*r.t ∣ p+r.h ∨ 4*r.t ∣ p+r.k) : Shared p r.t := by
  have dk : r.k ∣ r.d+r.e := ⟨r.f,r.second.trans (mul_comm _ _)⟩
  rcases hit with l | m
  · exact ⟨r.b,r.c,r.d,r.e,r.h,r.k,r.left.pb,r.left.pc,r.right.pb,r.right.pc,r.left.bc,
      r.right.bc,rfl,r.common.symm,r.dh,dk,l,reciprocal dl r.rel l⟩
  · exact ⟨r.d,r.e,r.b,r.c,r.k,r.h,r.right.pb,r.right.pc,r.left.pb,r.left.pc,r.right.bc,
      r.left.bc,r.common.symm,rfl,dk,r.dh,m,reciprocal dl ((mul_comm _ _).trans r.rel) m⟩

theorem shared_iff (hm : p%4 = 1) : (∃ t, Shared p t) ↔
    (∃ z : ℕ, z ∣ p+1 ∧ z%4 = 3) ∨
    ∃ r : Row, 4 ∣ r.L ∧ (4*r.t ∣ p+r.h ∨ 4*r.t ∣ p+r.k) := by
  constructor
  · rintro ⟨t,x⟩
    rcases normalize hm x with y | ⟨r,rfl,dl,h⟩
    · exact .inl y
    · exact .inr ⟨r,dl,h⟩
  rintro (test | ⟨r,dl,h⟩)
  · obtain ⟨a,f,b,c,s,u,left,right⟩ := (both_four hm).mpr test
    obtain ⟨h,eh⟩ := s.div
    obtain ⟨k,ek⟩ := u.div
    rw [hit_iff s.pa eh,one_mul] at left
    rw [hit_iff u.pa ek] at right
    exact ⟨b*c,b,c,b,c,h,k,s.pb,s.pc,s.pb,s.pc,s.bc,s.bc,rfl,rfl,
      ⟨a,eh.trans (mul_comm _ _)⟩,⟨f,ek.trans (mul_comm _ _)⟩,left,right⟩
  · exact ⟨r.t,r.shared dl h⟩

theorem Shared.solvable (x : Shared p t) (hp : p.Prime) (hm : p%4 = 1) : Solvable p := by
  obtain ⟨b,c,_,_,h,_,hb,hc,_,_,co,_,rfl,_,dh,_,two,_⟩ := x
  exact (divisor_iff hp hm).mpr ⟨b,c,h,hb,hc,co,dh,.inl two⟩

end ErdosStraus.Mixed
