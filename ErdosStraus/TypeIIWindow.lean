module

public import ErdosStraus.Construction
public import ErdosStraus.Multiplier

/-! For ordered triples with two multiples of p, the x and t searches
are complementary. This bound does not cover the one-multiple case. -/
public section
namespace ErdosStraus

/-- Recover the precise split and both scaled equations from the
given triple. This also distinguishes different solutions at one index. -/
theorem typeII_split_data {p x t Z : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hx : 0 < x) (ht : 0 < t) (tz : t < Z)
    (eq : 4*x*(p*t)*(p*Z) = p*((p*t)*(p*Z)+x*(p*Z)+x*(p*t))) :
    ∃ a d m : ℕ, 4*x = p+a ∧ 0 < a ∧ d*m = t^2 ∧ (4*t-1)*a = p+4*d ∧
      (4*t-1)*x = p*t+d ∧ (4*t-1)*Z = p*m+t ∧ a*(2*t-1) < p := by
  have hy := Nat.mul_pos hp.pos ht
  have yz := Nat.mul_lt_mul_of_pos_left tz hp.pos
  have hz := hy.trans yz
  have lx : p < 4*x := by
    apply Nat.lt_of_mul_lt_mul_right (a := p*t*(p*Z))
    rw [← mul_assoc (4*x) (p*t) (p*Z),eq]
    exact Nat.mul_lt_mul_of_pos_left (by have := Nat.mul_pos hx hz; omega) hp.pos
  let a := 4*x-p
  have hs : 4*x = p+a := by unfold a; omega
  obtain ⟨lo,hi⟩ := slice_bounds hp.pos hx hy yz hs eq
  have lower : x < a*t := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [mul_left_comm p a]; exact lo
  have upper : a*t < 2*x := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [mul_left_comm p a,mul_left_comm p 2]; exact hi
  have small : a < p := by have := Nat.mul_le_mul_left a ht; omega
  have curve : a*t*Z = x*(t+Z) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
    calc
      _ = a*(p*t)*(p*Z) := by ring
      _ = p*x*(p*t+p*Z) := slice_equation hs eq
      _ = _ := by ring
  have co := (Nat.coprime_mul_iff_right.mp (shift_coprime hp (by omega) small hs)).2
  obtain ⟨m,_,sum,prod⟩ := level_of_curve ht tz (by omega : 0 < a) co curve
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lower.le
  have dm : d*m = t^2 := by
    apply Nat.add_left_cancel (n := x*m)
    calc
      _ = a*t*m := by rw [← add_mul,← hd]
      _ = t*(t+Z) := by rw [sum]; ring
      _ = _ := by rw [← prod]; ring
  have fac : (4*t-1)*a = p+4*d := by
    apply Nat.add_right_cancel (m := a)
    calc
      _ = (4*t-1+1)*a := by ring
      _ = 4*(a*t) := by rw [show 4*t-1+1 = 4*t by omega]; ring
      _ = _ := by omega
  refine ⟨a,d,m,hs,by omega,dm,fac,?_,?_,?_⟩
  · apply Nat.add_right_cancel (m := x)
    calc
      _ = (4*t-1+1)*x := by ring
      _ = (4*x)*t := by rw [show 4*t-1+1 = 4*t by omega]; ring
      _ = _ := by rw [hs,add_mul,hd]; ring
  · apply Nat.add_right_cancel (m := Z)
    calc
      _ = (4*t-1+1)*Z := by ring
      _ = 4*(t*Z) := by rw [show 4*t-1+1 = 4*t by omega]; ring
      _ = _ := by rw [prod,← mul_assoc,hs,add_mul,← sum]; ring
  · rw [Nat.mul_sub,mul_one,show a*(2*t) = 2*(a*t) by ring]
    omega

/-- Every such solution appears in both parameterizations. The exact
divisor is d = a*t−x, and it satisfies (4*t−1)*a = p+4*d. -/
theorem typeII_indices {p x t Z : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hx : 0 < x) (ht : 0 < t) (xy : x < p*t) (tz : t < Z)
    (eq : 4*x*(p*t)*(p*Z) = p*((p*t)*(p*Z)+x*(p*Z)+x*(p*t))) :
    ∃ j : ℕ, 0 < j ∧ x = p/4+j ∧ Slice p x ∧ SplitHit p t ∧
      (4*j-1)*(2*t-1) < p := by
  obtain ⟨a,d,m,hs,ha,dm,fac,_,_,lt⟩ := typeII_split_data hp hm hx ht tz eq
  have yz := Nat.mul_lt_mul_of_pos_left tz hp.pos
  have hy := Nat.mul_pos hp.pos ht
  have hz := hy.trans yz
  exact ⟨x-p/4,by omega,by omega,
    ⟨_,_,xy,yz,(fractions_iff hp.pos hx hy hz).mpr eq⟩,
    ⟨d,m,dm,a,fac.symm⟩,by rwa [show 4*(x-p/4)-1 = a by omega]⟩

/-- Even after K failed tests from each side, one-multiple solutions
could still exist. The two-multiple case is exhausted at this cutoff. -/
theorem typeII_window {p x t Z K : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hx : 0 < x) (ht : 0 < t) (xy : x < p*t) (tz : t < Z)
    (eq : 4*x*(p*t)*(p*Z) = p*((p*t)*(p*Z)+x*(p*Z)+x*(p*t)))
    (bound : p ≤ (4*K+3)*(2*K+1)) :
    ∃ j : ℕ, 0 < j ∧ j ≤ K ∧ (Slice p (p/4+j) ∨ SplitHit p j) := by
  obtain ⟨j,hj,ex,slice,hit,prod⟩ := typeII_indices hp hm hx ht xy tz eq
  by_cases h : j ≤ K
  · exact ⟨j,hj,h,Or.inl (ex ▸ slice)⟩
  refine ⟨t,ht,?_,Or.inr hit⟩
  by_contra! high
  exact (not_le_of_gt prod) (bound.trans (Nat.mul_le_mul (by omega) (by omega)))

end ErdosStraus
