module

public import ErdosStraus.SplitClasses
public import ErdosStraus.DivisorSplit
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Fix any one denominator, without assuming it is the smallest. There
are two alternatives according to the number of multiples of p. Each
alternative supplies its own quadratic nonresidue.
-/
public section
namespace ErdosStraus.Coordinate
open scoped NumberTheorySymbols
variable {p x y z q t : ℕ}

/-- The other denominators can occur in either order, and need not exceed x. -/
@[expose] def Occurs (p x : ℕ) : Prop :=
  0 < x ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 4*x*y*z = p*(y*z+x*z+x*y)

theorem Occurs.lower (o : Occurs p x) (hp : 0 < p) : p < 4*x := by
  obtain ⟨hx,y,z,hy,hz,g⟩ := o
  apply Nat.lt_of_mul_lt_mul_right (a := y*z)
  rw [← mul_assoc (4*x),g]
  apply Nat.mul_lt_mul_of_pos_left _ hp
  exact (Nat.lt_add_of_pos_right (Nat.mul_pos hx hz)).trans_le (Nat.le_add_right _ _)

theorem Occurs.solvable (o : Occurs p x) : Solvable p := by
  obtain ⟨hx,y,z,hy,hz,g⟩ := o
  exact ⟨x,y,z,hx,hy,hz,g⟩

/-- The Type I pair parameter for the fixed nonmultiple x.
The positive number l is the difference 4xy − p(x+y). -/
structure Pair (p x q : ℕ) where
  y : ℕ
  Z : ℕ
  l : ℕ
  cross : q*y = p*x+l
  product : l*Z = x*y
  cop : p.Coprime l
  pos : 0 < l
  div : l ∣ x^2
  norm : q ∣ 4*l+p^2
  bound : l*q ≤ 2*x^2
  sign : J((l : ℤ) | p) = -1

/-- For a prescribed p-multiple, either p divides the corresponding
shift or that very shift is a quadratic nonresidue. -/
theorem multiple (hp : p.Prime) (hm : p%4 = 1) (o : Occurs p (p*t)) :
    p ∣ 4*t-1 ∨ J(((4*t-1 : ℕ) : ℤ) | p) = -1 := by
  obtain ⟨pos,y,z,hy,hz,eq⟩ := o
  have ht := Nat.pos_of_mul_pos_left pos
  by_cases h : p ∣ z
  · obtain ⟨u,rfl⟩ := h
    have hu := Nat.pos_of_mul_pos_left hz
    right
    apply split_hit_nonresidue hm ht
    apply (two_multiples_iff_split hp ht).mp
    refine ⟨y,u,hy,hu,(fractions_iff hp.pos hy pos hz).mpr ?_⟩
    calc
      _ = 4*(p*t)*y*(p*u) := by ring
      _ = _ := by rw [eq]; ring
  by_cases h' : p ∣ y
  · obtain ⟨u,rfl⟩ := h'
    have hu := Nat.pos_of_mul_pos_left hy
    right
    apply split_hit_nonresidue hm ht
    apply (two_multiples_iff_split hp ht).mp
    refine ⟨z,u,hz,hu,(fractions_iff hp.pos hz pos hy).mpr ?_⟩
    calc
      _ = 4*(p*t)*(p*u)*z := by ring
      _ = _ := by rw [eq]; ring
  obtain ⟨v,_,e,_⟩ := largest_shift hp h' h ht (by
    calc
      _ = 4*(p*t)*y*z := by ring
      _ = _ := by rw [eq]; ring)
  exact .inl ⟨v,by omega⟩

private theorem two (hp : p.Prime) (hm : p%4 = 1) (hx : 0 < x)
    (hs : 4*x = p+q) (hy : 0 < y) (hz : 0 < z) (le : y ≤ z)
    (eq : 4*x*(p*y)*(p*z) = p*((p*y)*(p*z)+x*(p*z)+x*(p*y))) :
    ∃ j : ℕ, 0 < j ∧ q*j ≤ 2*x ∧ J(((4*j-1 : ℕ) : ℤ) | p) = -1 := by
  have g := slice_equation hs eq
  have f : q*y*z = x*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
    calc
      _ = q*(p*y)*(p*z) := by ring
      _ = _ := by rw [g]; ring
  have b : q*y ≤ 2*x := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [f,show 2*x*z=x*(z+z) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨y,hy,b,split_hit_nonresidue hm hy
    ((two_multiples_iff_split hp hy).mp ⟨x,z,hx,hz,?_⟩)⟩
  exact (fractions_iff hp.pos hx (Nat.mul_pos hp.pos hy) (Nat.mul_pos hp.pos hz)).mpr eq

private theorem pair_sign {l : ℕ} (hm : p%4 = 1) (hs : 4*x = p+q)
    (cop : q.Coprime p) (hl : 0 < l) (dl : l ∣ x^2) (dv : q ∣ 4*l+p^2) :
    J((l : ℤ) | p) = -1 := by
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  have h : J((4*(l : ℤ)) | q) = J(-((p : ℤ)^2) | q) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -((p : ℤ)^2)-4*l = -↑(4*l+p^2 : ℕ) by push_cast; ring,dvd_neg]
    exact_mod_cast dv
  have gc : Int.gcd (p : ℤ) q = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  rw [jacobiSym.mul_left,jacobiSym.at_four oq,one_mul,transfer hm hs hl dl,
      jacobiSym.neg _ oq,ZMod.χ₄_nat_three_mod_four (by omega),pow_two,jacobiSym.mul_left,← pow_two,jacobiSym.sq_one gc] at h
  simpa using h

theorem build_pair {Z : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hx : 0 < x) (hy : 0 < y) (nx : ¬ p ∣ x) (ny : ¬ p ∣ y)
    (hs : 4*x = p+q)
    (eq : 4*x*y*(p*Z) = p*(y*(p*Z)+x*(p*Z)+x*y)) :
    ∃ r : Pair p x q, r.y = y ∧ r.Z = Z := by
  have g : q*y*Z = p*x*Z + x*y := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = q*y*(p*Z) := by ring
      _ = _ := by rw [slice_equation hs eq]; ring
  have lt : p*x < q*y := Nat.lt_of_mul_lt_mul_right (a := Z)
    (by rw [g]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hx hy))
  obtain ⟨l,h⟩ := Nat.exists_eq_add_of_le lt.le
  have hl : 0 < l := by omega
  have lZ : l*Z = x*y := by rw [h,add_mul] at g; exact Nat.add_left_cancel g
  have cp : q.Coprime p := (hp.coprime_iff_not_dvd.mpr (by
    intro d
    have v : p ∣ 4*x := by rw [hs]; exact dvd_add (dvd_refl _) d
    exact (hp.dvd_mul.mp v).elim
      (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)) nx)).symm
  have cl : p.Coprime l := hp.coprime_iff_not_dvd.mpr fun d =>
    (hp.dvd_mul.mp (dvd_trans d (show l ∣ x*y from ⟨Z,lZ.symm⟩))).elim nx ny
  have f : q*(l*Z) = p*x^2+l*x := by rw [lZ,show q*(x*y)=q*y*x by ring,h]; ring
  have dl : l ∣ x^2 := by
    apply cl.symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_right l x)).mpr
    rw [← f]
    exact Nat.dvd_mul_left_of_dvd (dvd_mul_right l _) _
  have norm : q ∣ 4*l+p^2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right q p)).mpr
    rw [show 4*l+p^2+q*p=4*l+(p+q)*p by ring,← hs,
        show 4*l+4*x*p=4*(p*x+l) by ring,← h]
    exact Nat.dvd_mul_left_of_dvd (dvd_mul_right q _) _
  have sign := pair_sign hm hs cp hl dl norm
  refine ⟨⟨y,Z,l,h,lZ,cl,hl,dl,norm,?_,sign⟩,rfl,rfl⟩
  obtain ⟨d,hd⟩ := dl
  have hd' := Nat.pos_of_mul_pos_left (show 0 < l*d by rw [← hd]; positivity)
  have co : q.Coprime l := by
    refine Nat.coprime_of_dvd fun r hr rq rl => ?_
    have rp : r ∣ p^2 := (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd rl 4)).mpr
      (dvd_trans rq norm)
    exact hr.ne_one (Nat.eq_one_of_dvd_one (by
      rw [← cp.gcd_eq_one]
      exact Nat.dvd_gcd rq (hr.dvd_of_dvd_pow rp)))
  have div : q ∣ 4*d+1 := by
    apply co.dvd_of_dvd_mul_left
    rw [show l*(4*d+1)=4*(l*d)+l by ring,← hd,
        show 4*x^2+l=4*x*x+l by ring,hs,
        show (p+q)*x+l=p*x+l+q*x by ring,← h]
    exact dvd_add (dvd_mul_right q _) (dvd_mul_right q _)
  obtain ⟨a,ha⟩ := div
  have hmod : (q*a)%4 = 1 := by omega
  rw [Nat.mul_mod,show q%4 = 3 by omega] at hmod
  have : 3 ≤ a := by omega
  have := Nat.mul_le_mul_left q this
  rw [hd,show 2*(l*d)=l*(2*d) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A dichotomy for any fixed denominator x coprime to p. In the
two-multiple case j indexes the smaller of the two p-multiples. -/
theorem nonmultiple (hp : p.Prime) (hm : p%4 = 1) (nx : ¬ p ∣ x)
    (hs : 4*x = p+q) (o : Occurs p x) :
    (∃ j : ℕ, 0 < j ∧ q*j ≤ 2*x ∧ J(((4*j-1 : ℕ) : ℤ) | p) = -1) ∨
      Nonempty (Pair p x q) := by
  obtain ⟨hx,y,z,hy,hz,eq⟩ := o
  have dyz : p ∣ y ∨ p ∣ z := by
    have d : p ∣ 4*x*(y*z) := ⟨_,by rw [← mul_assoc,eq]⟩
    exact hp.dvd_mul.mp ((hp.dvd_mul.mp d).resolve_left fun h =>
      (hp.dvd_mul.mp h).elim
        (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)) nx)
  have sw : 4*x*z*y = p*(z*y+x*y+x*z) := by
    calc
      _ = 4*x*y*z := by ring
      _ = _ := by rw [eq]; ring
  by_cases dy : p ∣ y
  · obtain ⟨a,rfl⟩ := dy
    by_cases dz : p ∣ z
    · obtain ⟨b,rfl⟩ := dz
      have ha := Nat.pos_of_mul_pos_left hy
      have hb := Nat.pos_of_mul_pos_left hz
      rcases le_total a b with le | le
      · exact .inl (two hp hm hx hs ha hb le eq)
      · exact .inl (two hp hm hx hs hb ha le sw)
    · obtain ⟨r,_,_⟩ := build_pair hp hm hx hz nx dz hs sw
      exact .inr ⟨r⟩
  · obtain ⟨a,rfl⟩ := dyz.resolve_left dy
    obtain ⟨r,_,_⟩ := build_pair hp hm hx hy nx dy hs eq
    exact .inr ⟨r⟩

end ErdosStraus.Coordinate
