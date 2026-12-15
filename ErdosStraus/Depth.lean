module

public import ErdosStraus.Exhaustive
public import ErdosStraus.Multiplier
public import ErdosStraus.Largest
import Mathlib.Algebra.GCDMonoid.Nat

/-! A finite depth bound for a search with four parameters. The bound
covers solutions if any exist. No existence assumption is built into it. -/
public section
namespace ErdosStraus

/-- If all first K shifts have been missed, the next shift is A = 4K+3.
The inequality is (p+A)² < 4(A²-1)(K+1), written without subtraction. -/
@[expose] def DepthBound (p K : ℕ) : Prop :=
  (p+(4*K+3))^2 + 4*(K+1) < 4*(4*K+3)^2*(K+1)

/-- The fourth search factors p²+4l, where l=4xy-p(x+y). -/
@[expose] def PairRoute (p l : ℕ) : Prop :=
  ∃ x y : ℕ, p < 4*x ∧ x < y ∧ (4*x-p)*(4*y-p) = p^2+4*l ∧
    l ∣ p*x*y ∧ l < p*x

/-- Each of the four branches describes a test at the given round. -/
@[expose] def DepthHit (p j : ℕ) : Prop :=
  Slice p (p/4+j) ∨ AtMultiplier p j ∨
  (∃ Z d : ℕ, 4*Z = p*(4*j-1)+1 ∧ 0 < d ∧ d < Z ∧ d ∣ Z^2 ∧ (4*j-1) ∣ Z+d) ∨
  PairRoute p j

theorem pair_eq {p x y l : ℕ} (hx : p < 4*x) (hy : p < 4*y) :
    (4*x-p)*(4*y-p) = p^2+4*l ↔ 4*x*y = p*(x+y)+l := by
  have h : (4*x-p)*(4*y-p)+4*(p*(x+y)) = p^2+4*(4*x*y) := by
    let a := 4*x-p
    let b := 4*y-p
    have ha : 4*x = p+a := by unfold a; omega
    have hb : 4*y = p+b := by unfold b; omega
    calc
      _ = a*b+p*(4*x+4*y) := by unfold a b; ring
      _ = p^2+(4*x)*(4*y) := by rw [ha,hb]; ring
      _ = _ := by ring
  rw [mul_add p x y] at h ⊢
  omega

theorem depth_hit_sound {p j : ℕ} (hp : 0 < p) (hj : 0 < j) (hit : DepthHit p j) :
    Solvable p := by
  rcases hit with ⟨y,z,hxy,hyz,h⟩ | ⟨x,a,hs,Y,Z,hy,hyz,s,t⟩ | ⟨Z,d,hs,h⟩ | ⟨x,y,hx,hxy,h,hd,lt⟩
  · have hx : 0 < p/4+j := by omega
    have hy := hx.trans hxy
    exact ⟨_,_,_,hx,hy,hy.trans hyz,(fractions_iff hp hx hy (hy.trans hyz)).mp h⟩
  · obtain ⟨hxy,hyz',he⟩ := multiplier_solution hp hs hy hyz s t
    have hx : 0 < x := by omega
    have hyp := hx.trans hxy
    exact ⟨_,_,_,hx,hyp,hyp.trans hyz',(fractions_iff hp hx hyp (hyp.trans hyz')).mp he⟩
  · obtain ⟨x,y,hx,hxy,hyz,eq⟩ :=
      (last_iff_divisor hp (by omega : 0 < 4*j-1) hs).mpr ⟨d,h⟩
    exact ⟨x,y,p*Z,hx,by omega,by omega,eq⟩
  · have eq := (pair_eq hx (by omega : p < 4*y)).mp h
    obtain ⟨z,hz⟩ := hd
    have hy : 0 < y := by omega
    have lt' : y < z := Nat.lt_of_mul_lt_mul_left (a := j) (by
      rw [← hz]; exact Nat.mul_lt_mul_of_pos_right lt hy)
    refine ⟨x,y,z,by omega,hy,by omega,?_⟩
    rw [eq,add_mul,← hz]
    ring

-- For A ≤ a ≤ p the quotient (p+a)²/a is decreasing.
private theorem ratio_bound {p A a : ℕ} (lo : A ≤ a) (hi : a ≤ p) :
    A*(p+a)^2 ≤ a*(p+A)^2 := by
  have le : A*a ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul (lo.trans hi) hi
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le le
  suffices A*(p+a)^2 + u*v = a*(p+A)^2 from this ▸ Nat.le_add_right _ _
  apply Nat.add_right_cancel (m := u*(A*a))
  calc
    _ = A*(p+a)^2+u*(A*a+v) := by ring
    _ = _ := by rw [← hv,hu]; ring

-- In both cases, if the first and last shifts have been missed, the
-- remaining parameter t satisfies A*a*t ≤ 4*x²+t.
private theorem small_index {p K x a t : ℕ} (bound : DepthBound p K)
    (hs : 4*x = p+a) (lo : 4*K+3 ≤ a) (hi : a ≤ p)
    (ineq : (4*K+3)*a*t ≤ 4*x^2+t) : t ≤ K := by
  let A := 4*K+3
  have hA : 0 < A := by unfold A; omega
  have ap : 0 < a := by omega
  by_contra! big
  have h1 : 4*A^2*t ≤ (p+A)^2 + 4*t := by
    apply Nat.le_of_mul_le_mul_left _ ap
    calc
      _ = 4*A*(A*a*t) := by ring
      _ ≤ 4*A*(4*x^2+t) := Nat.mul_le_mul_left _ ineq
      _ = A*(p+a)^2 + A*(4*t) := by rw [← hs]; ring
      _ ≤ a*(p+A)^2 + a*(4*t) := Nat.add_le_add (ratio_bound lo hi) (Nat.mul_le_mul_right _ lo)
      _ = _ := by ring
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show K+1 ≤ t by omega)
  have hu' := Nat.mul_le_mul_right u (show 4 ≤ 4*A^2 by
    have : 0 < A^2 := by positivity
    omega)
  rw [hu,mul_add (4*A^2)] at h1
  change (p+A)^2 + 4*(K+1) < 4*A^2*(K+1) at bound
  omega

-- Two equal denominators give (2u-p)(4v-p) = p². Every divisor of
-- p² is 1 mod 4, but 4v-p is 3 mod 4.
private theorem no_double {p u v : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (hu : 0 < u) (hv : 0 < v) (h : 4*u*v = p*(2*v+u)) : False := by
  have pos := hp.pos
  have l : p < 2*u := Nat.lt_of_mul_lt_mul_right (a := 2*v) (by
    rw [show 2*u*(2*v) = 4*u*v by ring,h]
    exact Nat.mul_lt_mul_of_pos_left (by omega) pos)
  have r : p < 4*v := Nat.lt_of_mul_lt_mul_right (a := u) (by
    rw [mul_right_comm,h]
    exact Nat.mul_lt_mul_of_pos_left (by omega) pos)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le l.le
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le r.le
  have prod : p*p = e*d := by
    apply Nat.add_left_cancel (n := p*p+p*(e+d))
    calc
      _ = 2*(p*(2*v+u)) := by
        rw [show 2*(p*(2*v+u)) = p*(4*v+2*u) by ring, hd,he]
        ring
      _ = (4*v)*(2*u) := by rw [← h]; ring
      _ = _ := by rw [hd,he]; ring
  obtain ⟨i,j,hi,hj,hij⟩ := exists_dvd_and_dvd_of_dvd_mul (show e ∣ p*p from ⟨d,prod⟩)
  have mod {t : ℕ} (ht : t ∣ p) : t % 4 = 1 := by
    rcases (Nat.dvd_prime hp).mp ht with rfl | rfl <;> omega
  have : e % 4 = 1 := by rw [hij,Nat.mul_mod,mod hi,mod hj]
  omega

/-- Repeats allowed in the conjecture cause no loss for these primes. -/
theorem ordered_strict {p x y z : ℕ} (hp : p.Prime) (hmod : p%4 = 1)
    (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z) (eq : 4*x*y*z = p*(y*z+x*z+x*y)) :
    x < y ∧ y < z := by
  have hy := hx.trans_le xy
  have hz := hy.trans_le yz
  constructor
  · apply lt_of_le_of_ne xy
    rintro rfl
    apply no_double hp hmod hx hz
    apply Nat.eq_of_mul_eq_mul_left hx
    calc
      _ = 4*x*x*z := by ring
      _ = _ := by rw [eq]; ring
  · apply lt_of_le_of_ne yz
    rintro rfl
    apply no_double hp hmod hy hx
    apply Nat.eq_of_mul_eq_mul_left hy
    calc
      _ = 4*x*y*y := by ring
      _ = _ := by rw [eq]; ring

-- The largest denominator always carries p. Otherwise put y = p*Y.
-- Rearranging gives (v*x-Y)*z = Y*x, which forces z ≤ Y*x < y.
theorem carries_prime {p x y z : ℕ} (hp : p.Prime) (hmod : p%4 = 1)
    (hx : 0 < x) (xy : x < y) (yz : y < z) (xp : x < p)
    (eq : 4*x*y*z = p*(y*z+x*z+x*y)) : p ∣ z := by
  have nx := Nat.not_dvd_of_pos_of_lt hx xp
  have n4 : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
  by_contra nz
  have d : p ∣ 4*x*y*z := ⟨_,eq⟩
  have dy := (hp.dvd_mul.mp ((hp.dvd_mul.mp d).resolve_right nz)).resolve_left
    (fun h => (hp.dvd_mul.mp h).elim n4 nx)
  obtain ⟨Y,rfl⟩ := dy
  have hY : 0 < Y := Nat.pos_of_ne_zero (fun h => by simp [h] at xy)
  have eq' : 4*x*z*(p*Y) = p*(z*(p*Y)+x*(p*Y)+x*z) := by
    rw [mul_right_comm,eq]
    ring
  obtain ⟨v,_,_,curve⟩ := largest_shift hp nx nz hY eq'
  have gt : Y < v*x := Nat.lt_of_mul_lt_mul_right (a := z) (by
    rw [curve]; exact Nat.mul_lt_mul_of_pos_left (by omega) hY)
  have h := Nat.mul_le_mul_right z (show Y+1 ≤ v*x from gt)
  rw [curve,add_mul,one_mul,mul_add] at h
  have := Nat.mul_lt_mul_of_pos_right xp hY
  rw [mul_comm x Y] at this
  omega

-- If both y and z are multiples, the smaller normalized denominator Y
-- has m ∣ Y² and aY < 2x. Thus m*a² < 4x².
private theorem both_multiples {p K x a Y Z : ℕ} (hp : p.Prime)
    (bound : DepthBound p K) (hs : 4*x = p+a) (lo : 4*K+3 ≤ a)
    (hx : 0 < x) (hy : 0 < Y) (hyz : Y < Z)
    (eq : 4*x*(p*Y)*(p*Z) = p*(p*Y*(p*Z)+x*(p*Z)+x*(p*Y))) :
    ∃ j, 0 < j ∧ j ≤ K ∧ DepthHit p j := by
  have h : a*(p*Y) < 2*(p*x) :=
    (slice_bounds hp.pos hx (Nat.mul_pos hp.pos hy)
      (Nat.mul_lt_mul_of_pos_left hyz hp.pos) hs eq).2
  have upper : a*Y < 2*x := Nat.lt_of_mul_lt_mul_left (a := p) (by
    rw [mul_left_comm p a, mul_left_comm p 2]; exact h)
  have ap : a < p := by
    have := Nat.mul_le_mul_left a hy
    omega
  have curve : a*Y*Z = x*(Y+Z) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
    calc
      _ = a*(p*Y)*(p*Z) := by ring
      _ = p*x*(p*Y+p*Z) := slice_equation hs eq
      _ = _ := by ring
  have cop := (Nat.coprime_mul_iff_right.mp (shift_coprime hp (by omega) ap hs)).2
  obtain ⟨m,hm,sum,prod⟩ := level_of_curve hy hyz (by omega : 0 < a) cop curve
  have sq : m ∣ Y^2 := by
    have h' : Y^2+x*m = m*(Y*a) := by
      rw [← prod]
      calc
        _ = Y*(Y+Z) := by ring
        _ = _ := by rw [sum]; ring
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left m x)).mpr ⟨Y*a,h'⟩
  have hsq := Nat.le_of_dvd (by positivity : 0 < Y^2) sq
  refine ⟨m,hm,small_index bound hs lo ap.le ?_,Or.inr (Or.inl ⟨x,a,hs,Y,Z,hy,hyz,sum,prod⟩)⟩
  calc
    _ ≤ a*a*Y^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ lo) hsq
    _ = (a*Y)^2 := by ring
    _ ≤ (2*x)^2 := Nat.pow_le_pow_left upper.le 2
    _ ≤ _ := by rw [show (2*x)^2 = 4*x^2 by ring]; omega

-- When only z = pZ is a multiple, v = (4Z-1)/p. The same sum/product
-- argument applied to x and y gives x+y = v*l, x*y = Z*l, and avl = 4x²+l.
theorem single_level {p x y Z a v : ℕ}
    (hs : 4*x = p+a) (xl : p < 4*x) (hx : 0 < x) (hxy : x < y)
    (hyz : y < p*Z) (hz : 0 < Z) (hv : 0 < v)
    (shift : 4*Z = p*v+1) (curve : v*x*y = Z*(x+y)) :
    a ≤ p ∧ ∃ l : ℕ, 0 < l ∧ x+y = v*l ∧ x*y = Z*l ∧
      v*a*l = 4*x^2+l ∧ PairRoute p l := by
  have ap : a ≤ p := by
    have vx : v*x < 2*Z := Nat.lt_of_mul_lt_mul_right (a := y) (by
      rw [curve,show 2*Z*y = Z*(y+y) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hz)
    have le : 2*x ≤ p := Nat.le_of_mul_le_mul_left (by
      rw [mul_left_comm v 2 x,mul_comm v p]
      omega) hv
    omega
  have cop : Nat.Coprime v Z := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have h1 := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left v Z) p
    have h2 := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right v Z) 4
    exact (Nat.dvd_add_iff_right h1).mpr (shift ▸ h2)
  obtain ⟨l,hl,sum,prod⟩ := level_of_curve hx hxy hv cop curve
  have key : v*a*l = 4*x^2+l := by
    apply Nat.add_left_cancel (n := p*v*l)
    calc
      _ = (p+a)*(v*l) := by ring
      _ = 4*x^2+4*(x*y) := by rw [← hs,← sum]; ring
      _ = 4*x^2+(4*Z)*l := by rw [prod]; ring
      _ = _ := by rw [shift]; ring
  refine ⟨ap,l,hl,sum,prod,key,?_⟩
  have zprod : l*(p*Z) = p*x*y := by rw [mul_assoc p x y,prod]; ring
  refine ⟨x,y,xl,hxy,(pair_eq xl (by omega : p < 4*y)).mpr ?_,⟨p*Z,zprod.symm⟩,?_⟩
  · calc
      _ = (4*Z)*l := by rw [mul_assoc,prod]; ring
      _ = _ := by rw [shift,sum]; ring
  · apply Nat.lt_of_mul_lt_mul_right (a := y)
    rw [← zprod]
    exact Nat.mul_lt_mul_of_pos_left hyz hl

private theorem one_multiple {p K x y Z a : ℕ} (hp : p.Prime) (hmod : p%4 = 1)
    (bound : DepthBound p K) (hs : 4*x = p+a) (lo : 4*K+3 ≤ a)
    (hx : 0 < x) (hxy : x < y) (hyz : y < p*Z) (hz : 0 < Z)
    (nx : ¬ p ∣ x) (ny : ¬ p ∣ y)
    (eq : 4*x*y*(p*Z) = p*(y*(p*Z)+x*(p*Z)+x*y)) :
    ∃ j, 0 < j ∧ j ≤ K ∧ DepthHit p j := by
  obtain ⟨v,hv,shift,curve⟩ := largest_shift hp nx ny hz eq
  have rem : v%4 = 3 := by
    have h : (p*v)%4 = 3 := by omega
    rw [Nat.mul_mod,hmod,one_mul,Nat.mod_mod] at h
    exact h
  by_cases small : (v+1)/4 ≤ K
  · let j := (v+1)/4
    have he : 4*j-1 = v := by unfold j; omega
    refine ⟨j, by unfold j; omega, small, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [he]
    obtain ⟨d,hd⟩ := (last_iff_divisor hp.pos hv shift).mp ⟨x,y,hx,hxy,hyz,eq⟩
    exact ⟨Z,d,shift,hd⟩
  have vlo : 4*K+3 ≤ v := by omega
  obtain ⟨ap,l,hl,_,_,key,pair⟩ := single_level hs (by omega) hx hxy hyz hz hv shift curve
  have le := Nat.mul_le_mul_right l (Nat.mul_le_mul_right a vlo)
  rw [key] at le
  exact ⟨l,hl,small_index bound hs lo ap le,Or.inr (Or.inr (Or.inr pair))⟩

/-- For primes p = 1 mod 4, success within the four bounded searches is
equivalent to solvability. In particular the reverse implication is
conditional on existence, not a proof of the Erdős–Straus conjecture. -/
theorem solvable_iff_depth {p K : ℕ} (hp : p.Prime) (hmod : p%4 = 1)
    (bound : DepthBound p K) :
    Solvable p ↔ ∃ j, 0 < j ∧ j ≤ K ∧ DepthHit p j := by
  constructor
  · intro h
    obtain ⟨x,y,z,hx,xy,yz,eq⟩ := sorted_solution h
    obtain ⟨lx,ux⟩ := sorted_first_bounds hp.pos hx xy yz eq
    obtain ⟨hxy,hyz⟩ := ordered_strict hp hmod hx xy yz eq
    have hy := hx.trans hxy
    have hz := hy.trans hyz
    have xp : x < p := by omega
    have nx := Nat.not_dvd_of_pos_of_lt hx xp
    by_cases small : x-p/4 ≤ K
    · refine ⟨x-p/4,by omega,small,Or.inl ?_⟩
      rw [Nat.add_sub_of_le (by omega : p/4 ≤ x)]
      exact ⟨y,z,hxy,hyz,(fractions_iff hp.pos hx hy hz).mpr eq⟩
    have hs : 4*x = p+(4*x-p) := by omega
    have lo : 4*K+3 ≤ 4*x-p := by omega
    obtain ⟨Z,rfl⟩ := carries_prime hp hmod hx hxy hyz xp eq
    have hZ : 0 < Z := Nat.pos_of_ne_zero (fun h => by simp [h] at hz)
    by_cases dy : p ∣ y
    · obtain ⟨Y,rfl⟩ := dy
      have hY : 0 < Y := Nat.pos_of_ne_zero (fun h => by simp [h] at hy)
      exact both_multiples hp bound hs lo hx hY (Nat.lt_of_mul_lt_mul_left hyz) eq
    · exact one_multiple hp hmod bound hs lo hx hxy hyz hZ nx dy eq
  · rintro ⟨j,hj,_,hit⟩
    exact depth_hit_sound hp.pos hj hit

/-- The form used by the integer search. The positive root is unique:
after division by A > 0, the left side increases and the right decreases. -/
theorem depth_bound_iff_cube {p K : ℕ} :
    DepthBound p K ↔ p^2+(2*p+1)*(4*K+3)+1 < (4*K+3)^3 := by
  unfold DepthBound
  ring_nf
  omega

/-- An easy-to-state (looser) sufficient cutoff of order p^(2/3). -/
theorem depth_bound_of_cube {p K : ℕ} (hk : 0 < K) (big : p^2 ≤ 16*K^3) :
    DepthBound p K := by
  let A := 4*K+3
  have pos : 7 ≤ A := by unfold A; omega
  change (p+A)^2+4*(K+1) < 4*A^2*(K+1)
  rcases le_total A p with small | large
  · have le := Nat.pow_le_pow_left (show p+A ≤ 2*p by omega) 2
    rw [show (2*p)^2 = 4*p^2 by ring] at le
    have expand : 4*A^2*(K+1) = 64*K^3+160*K^2+132*K+36 := by unfold A; ring
    omega
  · have le := Nat.pow_le_pow_left (show p+A ≤ 2*A by omega) 2
    rw [show (2*A)^2 = 4*A^2 by ring] at le
    have sq : 49 ≤ A^2 := Nat.pow_le_pow_left pos 2
    have b := Nat.mul_le_mul_right K sq
    rw [mul_add (4*A^2), mul_one, mul_assoc 4 (A^2) K]
    omega

end ErdosStraus
