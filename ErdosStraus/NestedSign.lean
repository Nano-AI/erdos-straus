module

public import ErdosStraus.Nested
public import ErdosStraus.PairFilter
import Mathlib.Data.Int.ModEq

/-!
The sign of a witness. Suppose n ≡ 1 mod 4 and the test succeeds with g and
a divisor k of 4g+1. Then k ≡ 3 mod 4 and 4g ≡ −1 mod k, so g has Jacobi
symbol −1 over k. The same holds over n, by the transfer used for the
pair filter. No primality is needed.

So a perfect square never passes the test, and for a prime p ≡ 1 mod 4 every
witness g is a quadratic nonresidue: the search cannot succeed before the
least nonresidue. The triple built from a success has gcd exactly g.
-/
public section
namespace ErdosStraus.Nested
open scoped NumberTheorySymbols

/-- A witness g has Jacobi symbol −1 over n. No primality is needed. -/
theorem witness_sign {n g k : ℕ} (hn : n % 4 = 1) (hg : 0 < g)
    (hk : k ∣ 4*g+1) (hd : 4*g ∣ n+k) : J((g : ℤ) | n) = -1 := by
  obtain ⟨a,ea⟩ := hd
  rw [mul_assoc] at ea
  have ok : Odd k := (Nat.odd_iff.mpr (by omega : (4*g+1)%2 = 1)).of_dvd_nat hk
  have k3 : k%4 = 3 := by omega
  have m : J(((4*g : ℕ) : ℤ) | k) = J(-1 | k) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show (-1 : ℤ) - ((4*g : ℕ) : ℤ) = -((4*g+1 : ℕ) : ℤ) by push_cast; ring, dvd_neg]
    exact_mod_cast hk
  rw [Nat.cast_mul,jacobiSym.mul_left,Nat.cast_ofNat,jacobiSym.at_four ok,one_mul,
    jacobiSym.neg _ ok,ZMod.χ₄_nat_three_mod_four k3,jacobiSym.one_left] at m
  rw [← ErdosStraus.transfer hn ea.symm hg
    (dvd_pow (dvd_mul_right g a) (by decide)),m]
  rfl

/-- The test never passes a perfect square. -/
theorem Test.not_square {n : ℕ} (t : Test n) : ¬IsSquare n := by
  rintro ⟨m,rfl⟩
  obtain ⟨g,k,hg,hk,hd⟩ := t
  have r : m*m%4 = 0 ∨ m*m%4 = 1 := by
    rw [Nat.mul_mod]
    have := Nat.mod_lt m (show 4 > 0 by norm_num)
    interval_cases m%4 <;> simp
  rcases r with r | r
  · have ok : Odd k := (Nat.odd_iff.mpr (by omega : (4*g+1)%2 = 1)).of_dvd_nat hk
    obtain ⟨a,ea⟩ := hd
    rw [mul_assoc] at ea
    have := Nat.odd_iff.mp ok
    omega
  · have s := witness_sign r hg hk hd
    have m0 : m ≠ 0 := by rintro rfl; simp at r
    have : NeZero m := ⟨m0⟩
    rw [jacobiSym.mul_right] at s
    rcases jacobiSym.trichotomy (g : ℤ) m with e | e | e <;> rw [e] at s <;> norm_num at s

theorem not_test_sq (m : ℕ) : ¬Test (m^2) :=
  fun t => t.not_square ⟨m,pow_two m⟩

/-- For a prime p ≡ 1 mod 4 every witness is a quadratic nonresidue. -/
theorem witness_nonresidue {p g k : ℕ} (_hp : p.Prime) (hm : p % 4 = 1) (hg : 0 < g)
    (hk : k ∣ 4*g+1) (hd : 4*g ∣ p+k) : ¬IsSquare ((g : ℕ) : ZMod p) := by
  have := ZMod.nonsquare_of_jacobiSym_eq_neg_one (witness_sign hm hg hk hd)
  rwa [Int.cast_natCast] at this

/-- The search cannot succeed while every g is a square modulo p. -/
theorem no_witness_below {p B : ℕ} (hm : p % 4 = 1)
    (sq : ∀ g, 0 < g → g ≤ B → J((g : ℤ) | p) = 1) :
    ∀ g k, 0 < g → g ≤ B → k ∣ 4*g+1 → ¬ 4*g ∣ p+k := by
  intro g k hg le hk hd
  have := (sq g hg le).symm.trans (witness_sign hm hg hk hd)
  norm_num at this

/-- The gcd of the triple built from a success is g. -/
theorem Data.gcd {p g k a h c : ℕ} (d : Data p g k a h c) (hp : p.Prime) (odd : p ≠ 2)
    (hg : 0 < g) : Nat.gcd (g*a) (Nat.gcd (g*a*c) (p*(g*c))) = g := by
  have na : ¬p ∣ a := fun z =>
    d.free hp odd hg (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right z g) c)
  have ap : Nat.gcd a p = 1 := ((hp.coprime_iff_not_dvd.mpr na).symm).gcd_eq_one
  have ac : Nat.gcd a c = 1 := by
    apply Nat.eq_one_of_dvd_one
    have u : Nat.gcd a c ∣ c+1 := by
      rw [d.next]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left a c) h
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right a c)).mpr u
  rw [show g*a*c = g*(c*a) by ring, show p*(g*c) = g*(c*p) by ring, Nat.gcd_mul_left,
    Nat.gcd_mul_left, Nat.gcd_mul_left, ap, mul_one, ac, mul_one]
