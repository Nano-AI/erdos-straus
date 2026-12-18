module

public import ErdosStraus.NestedForms
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Identities fix two of h, k, a in the cubic hka = n+k+a, or in the mutual form
k ∣ n+a, 4a ∣ n+k, and let the third run. If the modulus of such an identity is
m times a part on which n ≡ 1, the fixed pair satisfies a small equation in m.
For m = 11 the equations have only a few solutions: identities of this kind
reach the classes 7, 8 and 10 modulo 11 and never 2 or 6, and the classes 7, 8
and 10 do pass when n ≡ 1 modulo 4. Outside this family the Type I and Type II
identities of Elsholtz and Tao reach 2 and 6 modulo 11 once n ≡ 1 modulo 13.
-/
public section
namespace ErdosStraus.Nested

/-- Fixing h and k: if hk = mD+1 and n ≡ 1 mod D, then D divides h+1 and k+1. -/
theorem cover_hk {n h k a m D : ℕ} (e : h*k*a = n+k+a) (f : h*k = m*D+1)
    (one : n ≡ 1 [MOD D]) : ∃ u v, h+1 = u*D ∧ k+1 = v*D ∧ u*v*D = m+u+v := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp at f; obtain ⟨rfl, rfl⟩ := f; omega
    · exact hD
  have lin : m*D*a = n+k := by
    have : h*k*a = m*D*a + a := by rw [f]; ring
    omega
  obtain ⟨v, hv⟩ : D ∣ k+1 := by
    rw [add_comm]; exact (Nat.ModEq.dvd_iff (one.add_right k) dvd_rfl).mp ⟨m*a, by rw [← lin]; ring⟩
  obtain ⟨u, hu⟩ : D ∣ h+1 := by
    refine (Nat.dvd_add_right (dvd_mul_left D m)).mp ⟨h*v, ?_⟩
    have : h*(k+1) = h*k + h := by ring
    rw [hv, f] at this; linarith
  refine ⟨u, v, by rw [hu]; ring, by rw [hv]; ring, Nat.eq_of_mul_eq_mul_left hD ?_⟩
  have t : (h+1)*(k+1) + 1 = h*k + (h+1) + (k+1) := by ring
  rw [hu, hv, f] at t
  linarith

/-- Fixing a and k = mk': if n ≡ 1 mod 4a and mod k', then k' ∣ a+1 and 4a ∣ mk'+1. -/
theorem cover_ak_of_k {n a k m : ℕ} (dk : m*k ∣ n+a) (da : 4*a ∣ n+m*k)
    (h1 : n ≡ 1 [MOD 4*a]) (h2 : n ≡ 1 [MOD k]) :
    ∃ w z, a+1 = w*k ∧ m*k+1 = z*(4*a) ∧ k*(4*z*w) = 4*z+1+k*m := by
  obtain ⟨w, hw⟩ : k ∣ a+1 := by
    rw [add_comm]; exact (Nat.ModEq.dvd_iff (h2.add_right a) dvd_rfl).mp ((dvd_mul_left k m).trans dk)
  obtain ⟨z, hz⟩ : 4*a ∣ m*k+1 := by
    rw [add_comm]; exact (Nat.ModEq.dvd_iff (h1.add_right (m*k)) dvd_rfl).mp da
  have t := congrArg (4*z*·) hw
  refine ⟨w, z, by rw [hw]; ring, by rw [hz]; ring, ?_⟩
  linarith

/-- Fixing k and a = ma': if n ≡ 1 mod 4a' and mod k, then 4a' ∣ k+1 and k ∣ ma'+1. -/
theorem cover_ak_of_a {n a k m : ℕ} (dk : k ∣ n+m*a) (da : 4*(m*a) ∣ n+k)
    (h1 : n ≡ 1 [MOD 4*a]) (h2 : n ≡ 1 [MOD k]) :
    ∃ w z, k+1 = w*(4*a) ∧ m*a+1 = z*k ∧ a*(4*z*w) = z+1+a*m := by
  obtain ⟨w, hw⟩ : 4*a ∣ k+1 := by
    rw [add_comm]
    exact (Nat.ModEq.dvd_iff (h1.add_right k) dvd_rfl).mp
      ((mul_dvd_mul_left 4 (dvd_mul_left a m)).trans da)
  obtain ⟨z, hz⟩ : k ∣ m*a+1 := by
    rw [add_comm]; exact (Nat.ModEq.dvd_iff (h2.add_right (m*a)) dvd_rfl).mp dk
  have t := congrArg (z*·) hw
  refine ⟨w, z, by rw [hw]; ring, by rw [hz]; ring, ?_⟩
  linarith

/-- Fixing a and h with k ≡ 3 mod 4: if ha = mm'+1 and n ≡ 1 mod 4m', then m' ∣ a+1. -/
theorem cover_ah {n h k a m m' : ℕ} (e : h*k*a = n+k+a) (hk : k % 4 = 3)
    (f : h*a = m*m'+1) (one : n ≡ 1 [MOD 4*m']) :
    ∃ w, a+1 = w*m' ∧ m'*(h*w) = h+1+m'*m ∧ w % 4 = 3*m % 4 := by
  have hm : m' ≠ 0 := by
    rintro rfl; simp at f; obtain ⟨rfl, rfl⟩ := f; omega
  have lin : k*m*m' = n+a := by
    have : h*k*a = k*m*m' + k := by rw [show h*k*a = k*(h*a) by ring, f]; ring
    omega
  have c := one.add_right a
  rw [← lin] at c
  obtain ⟨w, hw⟩ : m' ∣ a+1 := by
    rw [add_comm]; exact (c.dvd_iff (dvd_mul_left m' 4)).mp (dvd_mul_left m' _)
  have t := congrArg (h*·) hw
  refine ⟨w, by rw [hw]; ring, by linarith, ?_⟩
  rw [add_comm, hw, mul_comm m' w] at c
  have r : k*m % 4 = w % 4 := Nat.ModEq.mul_right_cancel' hm c
  have s := Nat.mul_mod k m 4
  rw [hk] at s
  omega

theorem eleven_hk {n h k a D : ℕ} (e : h*k*a = n+k+a) (f : h*k = 11*D+1) (four : 4 ∣ D)
    (one : n ≡ 1 [MOD D]) : n % 11 = 7 ∨ n % 11 = 8 := by
  obtain ⟨u, v, hu, hv, uv⟩ := cover_hk e f one
  have lin : 11*D*a = n+k := by
    have : h*k*a = 11*D*a + a := by rw [f]; ring
    omega
  have hD : 4 ≤ D := by
    have : D ≠ 0 := by rintro rfl; omega
    omega
  have pu : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have pv : 1 ≤ v := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have b : 4*(u*v) ≤ u*v*D := by nlinarith
  have bu : u ≤ 4 := by nlinarith
  have bv : v ≤ 4 := by nlinarith
  have hD4 : D = 4 := by interval_cases u <;> interval_cases v <;> omega
  subst hD4
  interval_cases u <;> interval_cases v <;> omega

theorem eleven_ak_of_k {n a k : ℕ} (dk : 11*k ∣ n+a) (da : 4*a ∣ n+11*k)
    (h1 : n ≡ 1 [MOD 4*a]) (h2 : n ≡ 1 [MOD k]) : n % 11 = 8 ∨ n % 11 = 10 := by
  obtain ⟨w, z, hw, hz, eq⟩ := cover_ak_of_k dk da h1 h2
  have d : 11 ∣ n+a := (dvd_mul_right 11 k).trans dk
  have pk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have pz : 1 ≤ z := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have pw : 1 ≤ w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have b : 4*z*w ≤ 4*z+12 := by nlinarith [Nat.mul_le_mul_right z pk]
  have bw : w ≤ 4 := by nlinarith
  interval_cases w
  · have bz : z ≤ 5 := by
      rcases Nat.lt_or_ge k 2 with lt | ge
      · interval_cases k; omega
      · nlinarith
    interval_cases z <;> omega
  all_goals
    have bz : z ≤ 3 := by omega
    interval_cases z <;> omega

theorem eleven_ak_of_a {n a k : ℕ} (dk : k ∣ n+11*a) (da : 4*(11*a) ∣ n+k)
    (h1 : n ≡ 1 [MOD 4*a]) (h2 : n ≡ 1 [MOD k]) :
    n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10 := by
  obtain ⟨w, z, hw, hz, eq⟩ := cover_ak_of_a dk da h1 h2
  have d : 11 ∣ n+k := dvd_trans ⟨4*a, by ring⟩ da
  have pa : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have pz : 1 ≤ z := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have pw : 1 ≤ w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have b : 4*z*w ≤ z+12 := by nlinarith [Nat.mul_le_mul_right z pa]
  have bw : w ≤ 3 := by nlinarith
  have bz : z ≤ 4 := by nlinarith
  interval_cases w <;> interval_cases z <;> omega

theorem eleven_ah {n h k a m' : ℕ} (e : h*k*a = n+k+a) (hh : h % 4 = 3) (hk : k % 4 = 3)
    (f : h*a = 11*m'+1) (one : n ≡ 1 [MOD 4*m']) :
    n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10 := by
  obtain ⟨w, hw, eq, wm⟩ := cover_ah e hk f one
  have lin : 11*(k*m') = n+a := by
    have : h*k*a = 11*(k*m') + k := by rw [show h*k*a = k*(h*a) by ring, f]; ring
    omega
  have pm : 1 ≤ m' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have pw : 1 ≤ w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have b : h*w ≤ h+12 := by nlinarith [Nat.mul_le_mul_right h pm]
  have h3 : 3 ≤ h := by omega
  have bw : w ≤ 5 := by nlinarith
  have bh : h ≤ 23 := by
    rcases Nat.lt_or_ge w 2 with lw | lw
    · obtain rfl : w = 1 := by omega
      rcases Nat.lt_or_ge m' 2 with lt | ge
      · interval_cases m'; omega
      · nlinarith
    · nlinarith [Nat.mul_le_mul_left h lw]
  interval_cases w <;> interval_cases h <;> omega

/-- Any of the four kinds of identity with m = 11 leaves n in the classes 7, 8, 10
modulo 11, never 2 or 6. -/
theorem eleven_cover {n : ℕ}
    (H : (∃ h k a D, h*k*a = n+k+a ∧ h*k = 11*D+1 ∧ 4 ∣ D ∧ n ≡ 1 [MOD D]) ∨
      (∃ a k, 11*k ∣ n+a ∧ 4*a ∣ n+11*k ∧ n ≡ 1 [MOD 4*a] ∧ n ≡ 1 [MOD k]) ∨
      (∃ a k, k ∣ n+11*a ∧ 4*(11*a) ∣ n+k ∧ n ≡ 1 [MOD 4*a] ∧ n ≡ 1 [MOD k]) ∨
      (∃ h k a m', h*k*a = n+k+a ∧ h % 4 = 3 ∧ k % 4 = 3 ∧ h*a = 11*m'+1 ∧
        n ≡ 1 [MOD 4*m'])) :
    n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10 := by
  rcases H with ⟨h, k, a, D, e, f, four, one⟩ | ⟨a, k, dk, da, h1, h2⟩ |
    ⟨a, k, dk, da, h1, h2⟩ | ⟨h, k, a, m', e, hh, hk, f, one⟩
  · have := eleven_hk e f four one; omega
  · have := eleven_ak_of_k dk da h1 h2; omega
  · exact eleven_ak_of_a dk da h1 h2
  · exact eleven_ah e hh hk f one

/-- The classes 10, 7 and 8 modulo 11 inside n ≡ 1 modulo 4 pass. -/
theorem test_of_mod_44 {n : ℕ} (h : n % 44 = 21 ∨ n % 44 = 29 ∨ n % 44 = 41) : Test n := by
  rcases h with h | h | h
  · exact ⟨(n+11)/4, 11, by omega, ⟨(n+12)/11, by omega⟩, ⟨1, by omega⟩⟩
  · exact ⟨11, 15, by omega, ⟨3, by omega⟩, ⟨(n+15)/44, by omega⟩⟩
  · exact ⟨11, 3, by omega, ⟨15, by omega⟩, ⟨(n+3)/44, by omega⟩⟩

/-- Type I: if ce = a+b and 4abd = ne+1, then (adc, bdc, nabd). -/
theorem rep_of_typeI {n a b c d e : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (s : c*e = a+b) (t : 4*a*b*d = n*e+1) :
    Coordinate.Represents n (a*d*c) (b*d*c) (n*a*b*d) := by
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = n*a*b*d*d*c*c*(4*a*b*d) := by ring
    _ = n*a*b*d*d*c*(n*(c*e)+c) := by rw [t]; ring
    _ = _ := by rw [s]; ring

/-- Type II: if ce = a+b and 4abd = n+e, then (abd, nadc, nbdc). -/
theorem rep_of_typeII {n a b c d e : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (s : c*e = a+b) (t : 4*a*b*d = n+e) :
    Coordinate.Represents n (a*b*d) (n*a*d*c) (n*b*d*c) := by
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = n*n*a*b*d*d*c*c*(4*a*b*d) := by ring
    _ = n*n*a*b*d*d*c*(c*n+c*e) := by rw [t]; ring
    _ = _ := by rw [s]; ring

/-- Reaches 2 and 6 mod 11, which `eleven_cover` shows the nested family misses on n ≡ 1. -/
theorem solvable_of_mod_143 {n : ℕ} (h : n % 143 = 79 ∨ n % 143 = 105) : Solvable n := by
  have hn : 0 < n := by omega
  rcases h with h | h
  · obtain ⟨e, he⟩ : ∃ e, n+64 = 143*e := ⟨n/143+1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, b+4 = 9*e := ⟨9*e-4, by omega⟩
    exact ⟨_, _, _, rep_of_typeII (a := 4) (c := 9) (b := b) (d := 1) (e := e) hn (by norm_num)
      (by omega) (by norm_num) (by norm_num) (by omega) (by omega)⟩
  · obtain ⟨e, he⟩ : ∃ e, n+324 = 143*e := ⟨n/143+3, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, b+9 = 4*e := ⟨4*e-9, by omega⟩
    exact ⟨_, _, _, rep_of_typeII (a := 9) (c := 4) (b := b) (d := 1) (e := e) hn (by norm_num)
      (by omega) (by norm_num) (by norm_num) (by omega) (by omega)⟩

end ErdosStraus.Nested
