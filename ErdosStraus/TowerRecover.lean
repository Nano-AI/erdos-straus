module

public import ErdosStraus.TowerRange

/-!
Recovery of the multiplier and the divisor at a fixed exponent. For the
last two columns one can use the same b-entry with multiplier s or vs.
-/
public section
namespace ErdosStraus.Tower.Choice
variable {p n L v s t : ℕ} (d e : Choice p L v n)

private theorem scale_fit (h : s ≤ L) (hv : 0 < v) : s*2 < 2*(v*L)+1 := by
  have := Nat.le_mul_of_pos_left L hv
  omega

private theorem scale_a (ls : s ≤ L) (lt : t ≤ L)
    (eq : s*(base p n+d.q) = t*(base p n+e.q)) : s = t := by
  have hv := d.pos.trans d.wide
  have rq := d.good.2.2.2.2
  have re := e.good.2.2.2.2
  by_cases h : n = 1
  · rw [base,ite_eq_left h] at eq
    have md := ((rq.add_left 1).mul_left s).symm
    rw [eq] at md
    have z := md.trans ((re.add_left 1).mul_left t)
    have := z.eq_of_lt_of_lt (scale_fit ls hv) (scale_fit lt hv)
    omega
  have dz := (base_dvd (n := n) (p := p) (by have := d.exponent; omega)).modEq_zero_nat
  have x := ((dz.add_right d.q).mul_left s).symm
  rw [eq] at x
  have z := x.trans ((dz.add_right e.q).mul_left t)
  rw [zero_add,zero_add] at z
  have hi : s*d.q < p := (Nat.mul_le_mul_right _ ls).trans_lt (by have := d.good.2.1; omega)
  have hj : t*e.q < p := (Nat.mul_le_mul_right _ lt).trans_lt (by have := e.good.2.1; omega)
  have qe := z.eq_of_lt_of_lt hi hj
  have y := (rq.mul_left s).symm
  rw [qe] at y
  have u := y.trans (re.mul_left t)
  simp only [mul_one] at u
  exact u.eq_of_lt_of_lt (by have := scale_fit ls hv; omega) (by have := scale_fit lt hv; omega)

theorem recover_a (ps : 0 < s) (ls : s ≤ L) (lt : t ≤ L)
    (eq : s*d.row.a = t*e.row.a) : s = t ∧ d.q = e.q := by
  have a := congrArg (L * ·) eq
  rw [mul_left_comm L s,mul_left_comm L t,d.data.start,e.data.start] at a
  have st := d.scale_a e ls lt a
  subst t
  exact ⟨rfl,Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left ps a)⟩

private theorem small_term (hs : s ≤ v*L) : s*d.u < v*p+1 := by
  have low : v*L < d.q := by
    have := d.good.1
    rw [mul_assoc,mul_add,mul_one,mul_comm L v] at this
    omega
  have up := Nat.pos_of_mul_pos_left (show 0 < d.q*d.u by rw [d.factor]; omega)
  rw [← d.factor]
  exact Nat.mul_lt_mul_of_pos_right (hs.trans_lt low) up

private theorem small_scale (d : Choice p L v n) (hs : s ≤ v*L) : s < p := by
  have lo := d.good.1
  rw [mul_assoc,mul_add,mul_one,mul_comm L v] at lo
  have := (d.good.small d.pos).2.1
  omega

private theorem scale_b (ls : s ≤ v*L) (lt : t ≤ v*L)
    (eq : s*(base p n*d.u+(v*p+1)) = t*(base p n*e.u+(v*p+1))) : s = t := by
  by_cases h : n = 1
  · rw [base,ite_eq_left h,one_mul,one_mul,mul_add s,mul_add t] at eq
    have sd := d.small_term ls
    have te := e.small_term lt
    rcases lt_trichotomy s t with st | st | st
    · have g := Nat.mul_le_mul_right (v*p+1) (show s+1 ≤ t from st)
      rw [add_mul,one_mul] at g
      omega
    · exact st
    · have g := Nat.mul_le_mul_right (v*p+1) (show t+1 ≤ s from st)
      rw [add_mul,one_mul] at g
      omega
  have dz := (base_dvd (n := n) (p := p) (by have := d.exponent; omega)).modEq_zero_nat
  have sep (a : ℕ) : base p n*a+(v*p+1) ≡ 1 [MOD p] := by
    simpa only [zero_mul,zero_add] using
      (dz.mul_right a).add ((dvd_mul_left p v).modEq_zero_nat.add_right 1)
  have x := ((sep d.u).mul_left s).symm
  rw [eq] at x
  have z := x.trans ((sep e.u).mul_left t)
  rw [mul_one,mul_one] at z
  exact z.eq_of_lt_of_lt (d.small_scale ls) (e.small_scale lt)

theorem recover_b (ps : 0 < s) (ls : s ≤ v*L) (lt : t ≤ v*L)
    (eq : s*d.row.b = t*e.row.b) : s = t ∧ d.q = e.q := by
  have w := congrArg (L * ·) (congrArg (v * ·) eq)
  rw [mul_left_comm v s,mul_left_comm v t,d.data.ratio,e.data.ratio,
      mul_left_comm L s,mul_left_comm L t,d.expanded,e.expanded] at w
  have st := d.scale_b e ls lt w
  subst t
  have ue := Nat.eq_of_mul_eq_mul_left (base_pos d.prime.pos)
    (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left ps w))
  have up := Nat.pos_of_mul_pos_left (show 0 < d.q*d.u by rw [d.factor]; omega)
  refine ⟨rfl,Nat.eq_of_mul_eq_mul_right up ?_⟩
  rw [d.factor,ue,e.factor]

end ErdosStraus.Tower.Choice
