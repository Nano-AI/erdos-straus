module

public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The usual three-term formulation allows repeated denominators. -/
public section

namespace ErdosStraus

/-- Cross multiplication keeps numerical certificates in exact natural arithmetic. -/
@[expose] def Solvable (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

/-- This is the open problem, stated as a proposition. -/
def Conjecture : Prop := ∀ n : ℕ, 2 ≤ n → Solvable n

theorem fractions_iff {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (4 / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      4 * x * y * z = n * (y * z + x * z + x * y) := by
  field_simp
  norm_cast
  rw [add_mul]

/-- Multiply all three denominators by the same positive factor. -/
theorem scale {n k : ℕ} (h : Solvable n) (hk : 0 < k) : Solvable (n * k) := by
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := h
  refine ⟨x*k, y*k, z*k, by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = (4*x*y*z) * k^3 := by ring
    _ = _ := by rw [he]; ring

theorem conjecture_iff_primes : Conjecture ↔ ∀ p : ℕ, Nat.Prime p → Solvable p := by
  constructor
  · exact fun h p hp => h p hp.two_le
  · intro h n hn
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact scale (h p hp) (Nat.pos_of_ne_zero (by intro hk; simp [hk] at hn))

theorem even_case (k : ℕ) (hk : 0 < k) : Solvable (2*k) :=
  scale (n := 2) ⟨1, 2, 2, by decide⟩ hk

theorem three_mod_four (k : ℕ) : Solvable (4*k + 3) := by
  let t := 2 * (k+1) * (4*k+3)
  refine ⟨k+1, t, t, by omega, by unfold t; positivity, by unfold t; positivity, ?_⟩
  unfold t
  ring

/-- Given a = 4x - n and b = nx, the two factors d and e of b²
determine y and z by ay = b+d and az = b+e. -/
theorem of_factor_pair {n x a d e y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (ha : 0 < a) (hshift : 4*x = n + a)
    (hpair : d*e = (n*x)^2) (hy : a*y = n*x + d) (hz : a*z = n*x + e) :
    Solvable n := by
  have hpos : 0 < n*x := by positivity
  have hy' : 0 < y := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hy; omega
  have hz' : 0 < z := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hz; omega
  have hrem : a*y*z = n*x*(y + z) := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      _ = (a*y)*(a*z) := by ring
      _ = n*x*(n*x+d + (n*x+e)) := by
        rw [hy, hz]
        ring_nf
        rw [hpair]
        ring
      _ = _ := by rw [← hy, ← hz]; ring
  refine ⟨x, y, z, hx, hy', hz', ?_⟩
  rw [hshift, add_mul, add_mul, hrem]
  ring

/-- Split x = m*u*v so that the shift a divides u+v.
The resulting denominators are x, n*m*u*k and n*m*v*k. -/
theorem of_product {n m u v a k : ℕ} (hn : 0 < n) (hx : 0 < m*u*v) (ha : 0 < a)
    (hshift : 4*(m*u*v) = n + a) (hk : u + v = a*k) : Solvable n := by
  apply of_factor_pair hn hx ha hshift (d := n*m*u^2) (e := n*m*v^2)
    (y := n*m*u*k) (z := n*m*v*k)
  · ring
  · calc
      _ = n*m*u*(a*k) := by ring
      _ = _ := by rw [← hk]; ring
  · calc
      _ = n*m*v*(a*k) := by ring
      _ = _ := by rw [← hk]; ring

/-- The choice d = n works whenever the shift a divides x+1. -/
theorem of_shift {n x a k : ℕ} (hn : 0 < n) (hx : 0 < x) (ha : 0 < a)
    (hshift : 4*x = n + a) (hk : x + 1 = a*k) : Solvable n :=
  of_product (m := 1) (u := 1) (v := x) (k := k) hn (by simpa using hx) ha
    (by simpa using hshift) (by rw [add_comm]; exact hk)

/-- Factor n+4 into two numbers that are both 3 modulo 4. -/
theorem of_add_four {n i j : ℕ} (h : n + 4 = (4*i+3)*(4*j+3)) : Solvable n := by
  apply of_shift (x := (4*i+3)*j + 4*i+2) (a := 4*i+3) (k := j+1)
  · ring_nf at h
    omega
  · positivity
  · omega
  · ring_nf at h ⊢
    omega
  · ring

/-- Specialize the first factor to 11. This progression includes 1129 = 44·25 + 29. -/
theorem twenty_nine_mod_forty_four (t : ℕ) : Solvable (44*t + 29) :=
  of_add_four (i := 2) (j := t) (by ring)

theorem example_1129 : Solvable 1129 := twenty_nine_mod_forty_four 25

/-- Fix m = 3, u = 6, k = 1 and vary v = t+1. -/
theorem sixty_five_mod_seventy_one (t : ℕ) : Solvable (71*t + 65) :=
  of_product (m := 3) (u := 6) (v := t+1) (a := t+7) (k := 1)
    (by omega) (by positivity) (by omega) (by ring) (by ring)

/-- 1201 + 4 = 5·241 escapes the first construction. -/
theorem example_1201 : Solvable 1201 := sixty_five_mod_seventy_one 16

/-- The fixed-x curve after clearing denominators. -/
theorem slice_equation {n x a y z : ℕ} (hshift : 4*x = n + a)
    (h : 4*x*y*z = n*(y*z + x*z + x*y)) :
    a*y*z = n*x*(y+z) := by
  apply Nat.add_left_cancel (n := n*y*z)
  calc
    _ = (n+a)*y*z := by ring
    _ = _ := by rw [← hshift, h]; ring

/-- For y < z, the middle denominator lies strictly between nx/a and 2nx/a.
Both bounds are exact integer comparisons, with no rounding. -/
theorem slice_bounds {n x a y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hyz : y < z)
    (hshift : 4*x = n + a) (h : 4*x*y*z = n*(y*z + x*z + x*y)) :
    n*x < a*y ∧ a*y < 2*(n*x) := by
  have rem := slice_equation hshift h
  have pos : 0 < n*x := Nat.mul_pos hn hx
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := z)
    rw [rem]
    exact Nat.mul_lt_mul_of_pos_left (by omega) pos
  · apply Nat.lt_of_mul_lt_mul_right (a := z)
    calc
      _ = n*x*(y+z) := rem
      _ < n*x*(z+z) := Nat.mul_lt_mul_of_pos_left (by omega) pos
      _ = _ := by ring

/-- A necessary condition on a prescribed first denominator. Every solution
gives a divisor d of (nx)² with d ≡ -nx (mod a), where a = 4x - n. -/
theorem divisor_of_solution {n x a y z : ℕ}
    (hy : 0 < y) (hz : 0 < z) (hshift : 4*x = n + a)
    (h : 4*x*y*z = n*(y*z + x*z + x*y)) :
    ∃ d : ℕ, d ∣ (n*x)^2 ∧ a*y = n*x + d := by
  have rem := slice_equation hshift h
  have ly : n*x ≤ a*y := Nat.le_of_mul_le_mul_right
    (by rw [rem]; exact Nat.mul_le_mul_left _ (by omega)) hz
  have lz : n*x ≤ a*z := Nat.le_of_mul_le_mul_right
    (by rw [mul_right_comm a z y, rem]; exact Nat.mul_le_mul_left _ (by omega)) hy
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ly
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le lz
  refine ⟨d, ⟨e, ?_⟩, hd⟩
  apply Nat.add_left_cancel (n := (n*x)^2 + n*x*(d+e))
  calc
    _ = n*x*((n*x+d)+(n*x+e)) := by ring
    _ = a*(n*x*(y+z)) := by rw [← hd, ← he]; ring
    _ = (a*y)*(a*z) := by rw [← rem]; ring
    _ = _ := by rw [hd, he]; ring

/-- 1201 is a nonsquare modulo 11, but the resulting x = 303 fails.
Every divisor of (1201·303)² is 3^i·101^j·1201^k with i,j,k ≤ 2.
None has the required remainder 10. -/
theorem no_shift_eleven_1201 {y z : ℕ} (hy : 0 < y) (hz : 0 < z) :
    ¬ (4 / (1201 : ℚ) = 1 / (303 : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) := by
  intro h
  have eq := (fractions_iff (n := 1201) (x := 303) (by decide) (by decide) hy hz).mp h
  obtain ⟨d, hd, hdy⟩ := divisor_of_solution (a := 11) hy hz (by decide) eq
  have hr : d % 11 = 10 := by omega
  change d ∣ (3^2 * 101^2) * 1201^2 at hd
  obtain ⟨b, c, hb, hc, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 101)).mp hv
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 1201)).mp hc
  have avoid : ∀ i j k : Fin 3, (3^i.val * 101^j.val * 1201^k.val : ℕ) % 11 ≠ 10 := by decide
  exact avoid ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hr

/-- The nonsquare test passes for 1201 modulo 11. -/
theorem nonsquare_1201_mod_11 (t : ℕ) : t^2 % 11 ≠ 1201 % 11 := by
  have check : ∀ r : Fin 11, r.val ^ 2 % 11 ≠ 1201 % 11 := by decide
  rw [Nat.pow_mod]
  exact check ⟨t % 11, Nat.mod_lt _ (by decide)⟩

/-- At q = 23 the first denominator is 306, and we can finish. -/
theorem shift_twenty_three_1201 :
    4 / (1201 : ℚ) = 1 / (306 : ℚ) + 1 / (21618 : ℚ) + 1 / (61251 : ℚ) :=
  (fractions_iff (n := 1201) (x := 306) (y := 21618) (z := 61251)
    (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

private theorem mod_three_product {a b : ℕ} (ha : a % 3 ≠ 2) (hb : b % 3 ≠ 2) :
    (a*b) % 3 ≠ 2 := by
  rw [Nat.mul_mod]
  have casesA : a % 3 = 0 ∨ a % 3 = 1 := by omega
  rcases casesA with h | h <;> simp [h, hb]

/-- At the very first possible x for primes p ≡ 1 mod 12, there is a
distinct triple exactly when x has a divisor equal to 2 mod 3.
This is the shift 3 criterion, in divisor rather than prime factor form. -/
theorem first_slice_iff {p x : ℕ} (hp : Nat.Prime p) (hmod : p % 3 = 1)
    (hs : 4*x = p+3) :
    (∃ y z : ℕ, x < y ∧ y < z ∧
      4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      ∃ r : ℕ, r ∣ x ∧ r % 3 = 2 := by
  have hp' := hp.two_le
  have hx : 0 < x := by omega
  constructor
  · rintro ⟨y, z, hxy, hyz, eq⟩
    have hy : 0 < y := by omega
    have hz : 0 < z := by omega
    obtain ⟨d, hd, hdy⟩ := divisor_of_solution hy hz hs
      ((fractions_iff hp.pos hx hy hz).mp eq)
    have hb : (p*x) % 3 = 1 := by rw [Nat.mul_mod, hmod]; simp; omega
    have hr : d % 3 = 2 := by omega
    by_contra h
    have noTwo {a : ℕ} (ha : a ∣ p*x) : a % 3 ≠ 2 := by
      obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
      apply mod_three_product
      · rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;> omega
      · exact fun hv' => h ⟨v, hv, hv'⟩
    rw [pow_two] at hd
    obtain ⟨a, b, ha, hb', rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact mod_three_product (noTwo ha) (noTwo hb') hr
  · rintro ⟨r, ⟨s, rfl⟩, hr⟩
    let k := (r+1)/3
    have hk : 3*k = r+1 := by unfold k; omega
    have hkp : 0 < k := by omega
    have hsp : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hx
    let y := p*s*k
    have hxy : r*s < y := by
      have h₁ := Nat.mul_le_mul_left p hsp
      have h₂ := Nat.mul_le_mul_left (p*s) hkp
      unfold y
      omega
    have hy : 0 < y := by omega
    have hyz : y < y*r := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < r by omega) hy
    refine ⟨y, y*r, hxy, hyz, (fractions_iff hp.pos hx hy (hy.trans hyz)).mpr ?_⟩
    calc
      _ = p*y*(y*r) + p*(r*s)*y*(3*k) := by rw [hs]; unfold y; ring
      _ = _ := by rw [hk]; ring

end ErdosStraus
