module

public import ErdosStraus.SplitClasses
public import ErdosStraus.TypeIIWindow
import ErdosStraus.Contradiction

/-! Explicit finite windows following Elsholtz and Tao, §3 (arXiv:1107.1010).
Type I has just z divisible by p. We keep the first and last searches
and add the products g = c*d and h = u*c (their cd and ac). -/
public section
namespace ErdosStraus
open scoped NumberTheorySymbols

/-- A certificate for a Type I search. The two branches fix different
products of the parameters. The factor a is the shift 4*x-p. -/
@[expose] def ProductHit (p j : ℕ) : Prop :=
  ∃ u c d a : ℕ, 0 < u ∧ 0 < c ∧ 0 < d ∧ 0 < a ∧ a < p ∧
    4*(u*c*d) = p+a ∧ a ∣ p*u+c ∧ (c*d = j ∨ u*c = j)

/-- Recover x = ucd, y = bcd and z = pubd with b = (pu+c)/a. -/
theorem product_hit_sound {p j : ℕ} (hp : 0 < p) (hit : ProductHit p j) :
    Solvable p := by
  obtain ⟨u,c,d,a,hu,hc,hd,ha,_,shift,⟨b,hb⟩,_⟩ := hit
  have pos : 0 < b := Nat.pos_of_mul_pos_left (show 0 < a*b by rw [← hb]; positivity)
  have key : 4*(u*c*d)*b = p*(u+b)+c := by
    rw [shift,add_mul,← hb]; ring
  refine ⟨u*c*d,b*c*d,p*u*b*d,by positivity,by positivity,by positivity,?_⟩
  calc
    _ = p*u*b*c*d^2*(4*(u*c*d)*b) := by ring
    _ = _ := by rw [key]; ring

/-- For fixed g = cd the possible a divide p²+4cg. Conversely the
divisibility test is sufficient if the shift equation holds. -/
theorem product_factor_iff {p u c d a : ℕ} (hp : p.Prime) (ha : 0 < a) (ap : a < p)
    (shift : 4*(u*c*d) = p+a) :
    a ∣ p*u+c ↔ a ∣ p^2+4*c*(c*d) := by
  have cp := (Nat.coprime_mul_iff_right.mp (shift_coprime hp ha ap shift)).2
  have cg := Nat.Coprime.coprime_dvd_right
    (show c*d ∣ u*c*d by rw [mul_assoc]; exact dvd_mul_left _ _) cp
  have c4 : a.Coprime 4 := by
    have cc := (Nat.coprime_mul_iff_right.mp (shift_coprime hp ha ap shift)).1
    have cs : a.Coprime (4*(u*c*d)) := by
      rw [shift,add_comm]; exact Nat.coprime_self_add_right.mpr cc
    exact (Nat.coprime_mul_iff_right.mp cs).1
  have h : p^2+4*c*(c*d)+a*p = 4*(c*d)*(p*u+c) := by
    calc
      _ = (p+a)*p+4*c*(c*d) := by ring
      _ = _ := by rw [← shift]; ring
  conv_rhs => rw [Nat.dvd_add_iff_left (dvd_mul_right a p),h]
  exact ⟨fun dv => Nat.dvd_mul_left_of_dvd dv _,(c4.mul_right cg).dvd_of_dvd_mul_left⟩

/-- Necessary condition for both product searches. For g = cd the
divisor d is known before factoring p² + 4cg. -/
theorem product_nonresidue {p u c d a : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hu : 0 < u) (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (ap : a < p)
    (shift : 4*(u*c*d) = p+a) (div : a ∣ p*u+c) :
    J((d : ℤ) | p) = -1 := by
  have cp := (Nat.coprime_mul_iff_right.mp (shift_coprime hp ha ap shift)).2
  have cc := Nat.Coprime.coprime_dvd_right
    (show c ∣ u*c*d by rw [mul_comm u c,mul_assoc]; exact dvd_mul_right _ _) cp
  have du : u ∣ u*c*d := by rw [mul_assoc]; exact dvd_mul_right _ _
  have dd : u*d ∣ u*c*d := by rw [mul_right_comm]; exact dvd_mul_right _ _
  have test : a ∣ 1+4*u*(u*d) := by
    apply cc.dvd_of_dvd_mul_left
    rw [show c*(1+4*u*(u*d)) = p*u+c+a*u by
      calc
        _ = c+4*(u*c*d)*u := by ring
        _ = _ := by rw [shift]; ring]
    exact dvd_add div (dvd_mul_right _ _)
  have sign := x_test_nonresidue hp hm ap shift du dd (Or.inr test)
  have up : u < p := by
    have := Nat.le_of_dvd (by positivity : 0 < u*c*d) du
    omega
  have co := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu up)).symm
  have gc : Int.gcd (u : ℤ) p = 1 := by
    rw [Int.gcd_natCast_natCast]; exact co.gcd_eq_one
  rw [← mul_assoc,← pow_two,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,
    jacobiSym.sq_one' gc,one_mul] at sign
  exact sign

/-- If g and h are both large, the first shift a or last shift v must
be small. The Type II bound is included for the other kind of triple. -/
@[expose] def WindowBound (p K : ℕ) : Prop :=
  let A := 4*K+3
  p ≤ A*(2*K+1) ∧ p^3+7*A*p^2+16*(K+1)^3 < 16*A^2*(K+1)^3

private theorem cubic_estimate {p a A : ℕ} (lo : A ≤ a) (hi : a ≤ p) :
    A*(p+a)^3 ≤ a*(p^3+7*A*p^2) := by
  have e : a^2 ≤ p^2 := Nat.pow_le_pow_left hi 2
  have f := Nat.mul_le_mul_right p hi
  have sub : 3*p^2+3*(a*p)+a^2 ≤ 7*p^2 := by rw [← pow_two] at f; omega
  calc
    _ = A*p^3+A*a*(3*p^2+3*(a*p)+a^2) := by ring
    _ ≤ a*p^3+A*a*(7*p^2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ lo) (Nat.mul_le_mul_left _ sub)
    _ = _ := by ring

/-- The product identity is (v*a−1)g²h = 4x³.
The subtraction-free statement also works over natural numbers. -/
theorem small_product_index {p K x a v g h : ℕ} (bound : WindowBound p K)
    (hs : 4*x = p+a) (al : 4*K+3 ≤ a) (vl : 4*K+3 ≤ v) (ap : a ≤ p)
    (key : v*a*(g^2*h) = 4*x^3+g^2*h) : g ≤ K ∨ h ≤ K := by
  let A := 4*K+3
  let T := g^2*h
  have pos : 0 < a := by omega
  have le : 16*A^2*T ≤ p^3+7*A*p^2+16*T := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 16*A*(A*a*T) := by ring
      _ ≤ 16*A*(v*a*T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ vl))
      _ = A*(p+a)^3+A*(16*T) := by
        change v*a*T = 4*x^3+T at key
        rw [key,← hs]; ring
      _ ≤ a*(p^3+7*A*p^2)+a*(16*T) := Nat.add_le_add
        (cubic_estimate al ap) (Nat.mul_le_mul_right _ al)
      _ = _ := by ring
  by_contra! large
  have lt : (K+1)^3 ≤ T := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left large.1 2) large.2
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le lt
  have wle := Nat.mul_le_mul_right w (show 16 ≤ 16*A^2 by
    have : 0 < A^2 := by unfold A; positivity
    omega)
  have b : p^3+7*A*p^2+16*(K+1)^3 < 16*A^2*(K+1)^3 := bound.2
  rw [hw,mul_add (16*A^2)] at le
  omega

/-- First denominator, scaled denominator, last denominator, or one
of the two products. The old multiplier and pair tests are not needed. -/
@[expose] def WindowHit (p j : ℕ) : Prop :=
  Slice p (p/4+j) ∨ SplitHit p j ∨
  (∃ Z d : ℕ, 4*Z = p*(4*j-1)+1 ∧ 0 < d ∧ d < Z ∧ d ∣ Z^2 ∧ (4*j-1) ∣ Z+d) ∨
  ProductHit p j

theorem window_hit_sound {p j : ℕ} (hp : 0 < p) (hj : 0 < j) (hit : WindowHit p j) :
    Solvable p := by
  rcases hit with x | t | z | prod
  · exact depth_hit_sound hp hj (Or.inl x)
  · exact split_hit_solvable hp hj t
  · exact depth_hit_sound hp hj (Or.inr (Or.inr (Or.inl z)))
  · exact product_hit_sound hp prod

-- Once both denominator shifts exceed the search limit, split the pair
-- parameter l using l ∣ x². This avoids a full six-variable parametrization.
private theorem product_after_misses {p K x y Z a v : ℕ} (hp : p.Prime)
    (hm : p%4 = 1) (bound : WindowBound p K) (hs : 4*x = p+a)
    (al : 4*K+3 ≤ a) (vl : 4*K+3 ≤ v) (hx : 0 < x) (xy : x < y) (yz : y < p*Z)
    (hz : 0 < Z) (shift : 4*Z = p*v+1) (curve : v*x*y = Z*(x+y)) :
    ∃ j, 0 < j ∧ j ≤ K ∧ ProductHit p j := by
  obtain ⟨ap,l,_,sum,prod,key,_⟩ := single_level hs (by omega) hx xy yz hz (by omega) shift curve
  have dx : l ∣ x^2 := by
    have dl : l ∣ x*y := by rw [prod]; exact dvd_mul_left _ _
    apply (Nat.dvd_add_iff_left dl).mpr
    rw [pow_two,← mul_add,sum]
    exact Nat.dvd_mul_left_of_dvd (dvd_mul_left _ _) _
  obtain ⟨m,hx2⟩ := dx
  obtain ⟨c,u,d,hc,hu,hd,_,ex,el,_⟩ := split_parameters hx hx2.symm
  rw [mul_comm c u] at ex
  have eq : (c*d)^2*(u*c) = x*l := by rw [ex,el]; ring
  have e : v*a*((c*d)^2*(u*c)) = 4*x^3+(c*d)^2*(u*c) := by
    rw [eq,mul_left_comm (v*a) x,key]; ring
  have ap' : a < p := by omega
  have cp := (Nat.coprime_mul_iff_right.mp (shift_coprime hp (by omega) ap' hs)).2
  have cg := Nat.Coprime.coprime_dvd_right
    (show c*d ∣ x by rw [ex,mul_assoc]; exact dvd_mul_left _ _) cp
  have div : a ∣ p*u+c := by
    apply cg.dvd_of_dvd_mul_left
    refine ⟨y,?_⟩
    apply Nat.add_left_cancel (n := p*y)
    calc
      _ = p*(x+y)+l := by rw [ex,el]; ring
      _ = (4*Z)*l := by rw [shift,sum]; ring
      _ = 4*x*y := by rw [mul_assoc,← prod]; ring
      _ = _ := by rw [hs]; ring
  rcases small_product_index bound hs al vl ap e with small | small
  · exact ⟨c*d,by positivity,small,u,c,d,a,hu,hc,hd,by omega,ap',
      by rw [← ex,hs],div,Or.inl rfl⟩
  · exact ⟨u*c,by positivity,small,u,c,d,a,hu,hc,hd,by omega,ap',
      by rw [← ex,hs],div,Or.inr rfl⟩

/-- Exhaustive for both kinds of solutions at primes 1 modulo 4.
The sufficient bound grows like (p³/256)^(1/5) rounds. -/
theorem solvable_iff_window {p K : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (bound : WindowBound p K) :
    Solvable p ↔ ∃ j, 0 < j ∧ j ≤ K ∧ WindowHit p j := by
  constructor
  · intro sol
    obtain ⟨x,y,z,hx,xy,yz,eq⟩ := sorted_solution sol
    obtain ⟨lx,ux⟩ := sorted_first_bounds hp.pos hx xy yz eq
    obtain ⟨hxy,hyz⟩ := ordered_strict hp hm hx xy yz eq
    have hy := hx.trans hxy
    have hz := hy.trans hyz
    have xp : x < p := by omega
    have nx := Nat.not_dvd_of_pos_of_lt hx xp
    obtain ⟨Z,rfl⟩ := carries_prime hp hm hx hxy hyz xp eq
    have hZ : 0 < Z := Nat.pos_of_ne_zero (fun h => by simp [h] at hz)
    by_cases dy : p ∣ y
    · obtain ⟨t,rfl⟩ := dy
      have ht : 0 < t := Nat.pos_of_mul_pos_left hy
      obtain ⟨j,pos,le,h | h⟩ := typeII_window hp hm hx ht hxy
        (Nat.lt_of_mul_lt_mul_left hyz) eq bound.1
      · exact ⟨j,pos,le,Or.inl h⟩
      · exact ⟨j,pos,le,Or.inr (Or.inl h)⟩
    by_cases first : x-p/4 ≤ K
    · refine ⟨x-p/4,by omega,first,Or.inl ?_⟩
      rw [Nat.add_sub_of_le (by omega : p/4 ≤ x)]
      exact ⟨y,p*Z,hxy,hyz,(fractions_iff hp.pos hx hy hz).mpr eq⟩
    obtain ⟨v,hv,shift,curve⟩ := largest_shift hp nx dy hZ eq
    have rem : v%4 = 3 := by
      have h : (p*v)%4 = 3 := by omega
      rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod] at h
      exact h
    by_cases last : (v+1)/4 ≤ K
    · obtain ⟨d,hd⟩ := (last_iff_divisor hp.pos hv shift).mp ⟨x,y,hx,hxy,hyz,eq⟩
      refine ⟨(v+1)/4,by omega,last,Or.inr (Or.inr (Or.inl ?_))⟩
      rw [show 4*((v+1)/4)-1 = v by omega]
      exact ⟨Z,d,shift,hd⟩
    obtain ⟨j,pos,le,hit⟩ := product_after_misses hp hm bound
      (a := 4*x-p) (by omega) (by omega) (by omega) hx hxy hyz hZ shift curve
    exact ⟨j,pos,le,Or.inr (Or.inr (Or.inr hit))⟩
  · rintro ⟨j,hj,_,hit⟩
    exact window_hit_sound hp.pos hj hit

end ErdosStraus
