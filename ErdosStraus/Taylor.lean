module

public import ErdosStraus

/-! A Taylor polynomial on a fixed-x slice, and an integer exclusion
bound obtained from the exact remainder after the linear term. -/
public section
namespace ErdosStraus

/-- The surface near x = y = z = s = 3n/4. Use relative changes
x = s(1+u) and y = s(1+v). The terms remaining after degree two
have a numerator of degrees three and four and a denominator equal
to one at the origin. -/
theorem surface_quadratic {n s x y u v : ℚ} (hs : s = 3*n/4) (hn : n ≠ 0)
    (hx : x = s*(1+u)) (hy : y = s*(1+v)) (hd : 1+2*(u+v)+3*u*v ≠ 0) :
    n*x*y/(4*x*y-n*(x+y)) =
      s*(1-u-v+2*(u^2+u*v+v^2)) -
      s*((u+v)*(4*u^2+u*v+4*v^2)+6*u*v*(u^2+u*v+v^2))/(1+2*(u+v)+3*u*v) := by
  have den : 4*x*y-n*(x+y) = n*s*(1+2*(u+v)+3*u*v) := by rw [hx,hy,hs]; ring
  have sn : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero (by decide) hn) (by decide)
  rw [den,hx,hy]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero hn sn) hd), ← mul_assoc _ (n*s) _, mul_right_comm _ (n*s),
      sub_mul, div_mul_cancel₀ _ hd]
  ring

/-- With h = (2t-y)/t, the first terms are 2t + th + th² + ... . -/
@[expose] def taylorZ (t h : ℚ) : ℕ → ℚ
  | 0 => 2*t
  | k+1 => taylorZ t h k + t*h^(k+1)

/-- Exact for every degree k. In the ordered region t < y < 2t we have
0 < h < 1, so the error decreases geometrically. -/
theorem taylor_remainder {t y h : ℚ} (ht : t ≠ 0) (hh : h ≠ 1)
    (hy : y = t*(2-h)) (k : ℕ) :
    t*y/(y-t) = taylorZ t h k + t*h^(k+1)/(1-h) := by
  have hn := sub_ne_zero.mpr (Ne.symm hh)
  induction k with
  | zero =>
    rw [hy, show t*(2-h)-t = t*(1-h) by ring, taylorZ]
    field_simp
    ring
  | succ k ih =>
    rw [ih, taylorZ, pow_succ h (k+1)]
    field_simp
    ring

/-- If the integer solution is strictly above the diagonal, its scaled
height above the tangent line is a positive integer e. It satisfies
    (2b - ay)² = (ay - b)e,    e = a(y+z) - 4b.
Here b = nx and a = 4x - n. -/
theorem tangent_identity {a b y z : ℕ} (lo : b < a*y) (hi : a*y < 2*b)
    (curve : a*y*z = b*(y+z)) :
    ∃ e : ℕ, 0 < e ∧ a*(y+z) = 4*b+e ∧ (2*b-a*y)^2 = (a*y-b)*e := by
  let w := a*y-b
  let d := 2*b-a*y
  have hw : a*y = b+w := by unfold w; omega
  have hb : b = w+d := by unfold w d; omega
  have hd : 0 < d := by unfold d; omega
  have wz : w*z = b*y := by
    apply Nat.add_left_cancel (n := b*z)
    calc
      _ = (b+w)*z := by ring
      _ = _ := by rw [← hw, curve]; ring
  have id : w*(a*(y+z)) = w*(4*b)+d^2 := by
    calc
      _ = w*(a*y)+a*(w*z) := by ring
      _ = w*(a*y)+b*(a*y) := by rw [wz]; ring
      _ = _ := by rw [hw,hb]; ring
  have gap : 4*b < a*(y+z) := Nat.lt_of_mul_lt_mul_left (a := w) (by
    rw [id]
    exact Nat.lt_add_of_pos_right (by positivity))
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le gap.le
  rw [he, Nat.mul_add] at id
  exact ⟨e, by omega, he, (Nat.add_left_cancel id).symm⟩

/-- The smallest *positive* difference from 4b to a multiple of a
is a - (4b mod a). This includes the case a divides 4b. -/
private theorem min_gap {a b e s : ℕ} (he : 0 < e) (hs : a*s = 4*b+e) :
    a - (4*b) % a ≤ e := by
  have div := Nat.mod_add_div (4*b) a
  have lt : 4*b/a < s := Nat.lt_of_mul_lt_mul_left (a := a) (by omega)
  have le := Nat.mul_le_mul_left a (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at le
  omega

/-- A necessary condition for distinct ordered denominators. The entire
band violating this inequality contains no integer solution. -/
theorem taylor_exclusion {n x a y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (hyz : y < z) (hs : 4*x = n+a) (h : 4*x*y*z = n*(y*z+x*z+x*y)) :
    (a*y-n*x)*(a - (4*(n*x)) % a) ≤ (2*(n*x)-a*y)^2 := by
  obtain ⟨lo,hi⟩ := slice_bounds hn hx hy hyz hs h
  obtain ⟨e,he,hgap,heq⟩ := tangent_identity lo hi (slice_equation hs h)
  rw [heq]
  exact Nat.mul_le_mul_left _ (min_gap he hgap)

/-- The curve passes through z = 7.5 here. The gap alone rules out all
integer z greater than 6 at this x and y. -/
theorem excluded_at_six {z : ℕ} (hz : 6 < z) :
    ¬ 4 / (5 : ℚ) = 1 / 2 + 1 / 6 + 1 / (z : ℚ) := by
  intro h
  have eq := (fractions_iff (n := 5) (x := 2) (y := 6) (by decide) (by decide)
    (by decide) (by omega : 0 < z)).mp h
  have bad := taylor_exclusion (a := 3) (by decide) (by decide) (by decide) hz (by decide) eq
  exact (by decide : ¬ (16 : ℕ) ≤ 4) bad

end ErdosStraus
