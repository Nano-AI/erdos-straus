module

public import ErdosStraus.Nested
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Other forms of the one-divisor test. Writing 4g+1 = hk and n+k = 4ga, the
test is the single cubic hka = n+k+a with hk ≡ 1 modulo 4, and also a
factorization uv = hn+1 with h dividing u+1 and 4 dividing v. For a prime p
it is the pair of divisibilities k ∣ p+a and 4a ∣ p+k; for composite n this
fails, as n = 9 shows.

The cubic 4Abc = n+b+c gives the classical triple (Abc, nAb, nAc), with two
denominators divisible by n. A divisor of n+b that is −1 modulo 4b gives such
a cubic, and when p ≡ 1 modulo 4b the same divisor also passes the test.
Every solution of the cubic has a coordinate at most the cube root of 2n.
The construction of the test works for any numerator m in place of 4.
-/
public section
namespace ErdosStraus.Nested
open Coordinate

/-- The test as one cubic equation. -/
theorem test_iff_cubic {n : ℕ} :
    Test n ↔ ∃ h k a, 0 < a ∧ h*k*a = n+k+a ∧ h*k % 4 = 1 := by
  constructor
  · rintro ⟨g,k,hg,⟨h,eh⟩,⟨a,ea⟩⟩
    have hk : h*k = 4*g+1 := by rw [eh]; ring
    have pa : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | pa
      · have : k = 0 := by simp at ea; omega
        subst this; simp at eh
      · exact pa
    refine ⟨h,k,a,pa,?_,by omega⟩
    rw [hk]
    calc
      _ = 4*g*a+a := by ring
      _ = _ := by rw [← ea]
  · rintro ⟨h,k,a,pa,e,m⟩
    have one : h*k ≠ 1 := by
      intro h1
      rw [h1] at e
      have : k = 0 := by omega
      simp [this] at h1
    obtain ⟨g,hg⟩ : ∃ g, h*k = 4*g+1 := ⟨h*k/4,by omega⟩
    rw [hg] at e
    have t : (4*g+1)*a = 4*g*a+a := by ring
    exact ⟨g,k,by omega,⟨h,by rw [mul_comm k h]; omega⟩,⟨a,by omega⟩⟩

/-- The same as a factorization of h*n+1 into two factors that are −1 modulo h. -/
theorem test_iff_factor {n : ℕ} :
    Test n ↔ ∃ h u v, 0 < h ∧ u*v = h*n+1 ∧ h ∣ u+1 ∧ 4 ∣ v := by
  rw [test_iff_cubic]
  constructor
  · rintro ⟨h,k,a,pa,e,m⟩
    have ph : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at m)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' (Nat.mul_pos ph pa)
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le' (show 0 < h*k by omega)
    refine ⟨h,u,v,ph,?_,⟨a,by omega⟩,by omega⟩
    have t : (u+1)*(v+1) = h*n+(v+1)+(u+1) := by
      rw [← hu,← hv]
      calc
        _ = h*(h*k*a) := by ring
        _ = _ := by rw [e]; ring
    nlinarith
  · rintro ⟨h,u,v,ph,e,⟨a,ea⟩,⟨g,rfl⟩⟩
    have t : (u+1)*(4*g+1) = h*n+(u+1)+(4*g+1) := by nlinarith
    have d : h ∣ h*n+(u+1)+(4*g+1) := by
      rw [← t,ea]; exact dvd_mul_of_dvd_left (dvd_mul_right h a) _
    have d2 : h ∣ h*n+(u+1) := by rw [ea]; exact dvd_add (dvd_mul_right h n) (dvd_mul_right h a)
    obtain ⟨k,ek⟩ := (Nat.dvd_add_right d2).mp d
    have pa : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ea)
    refine ⟨h,k,a,pa,Nat.eq_of_mul_eq_mul_left ph ?_,by omega⟩
    calc
      _ = (h*a)*(h*k) := by ring
      _ = h*n+h*a+h*k := by rw [← ea,← ek,t]
      _ = _ := by ring

theorem test_of_mutual {n a k : ℕ} (ha : 0 < a) (co : k.Coprime a)
    (dk : k ∣ n+a) (da : 4*a ∣ n+k) : Test n := by
  obtain ⟨g,eg⟩ := da
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have : k = 0 := by simp at eg; omega
      subst this
      have := Nat.eq_zero_of_zero_dvd dk
      omega
    · exact hg
  have d : k ∣ a*(4*g+1) := by
    have e : a*(4*g+1) = (n+a)+k := by rw [show (n+a)+k = (n+k)+a by ring,eg]; ring
    rw [e]; exact dvd_add dk (dvd_refl k)
  exact ⟨g,k,hg,co.dvd_of_dvd_mul_left d,⟨a,by rw [eg]; ring⟩⟩

/-- For a prime the test is a pair of mutual divisibilities. -/
theorem test_iff_mutual {p : ℕ} (hp : p.Prime) :
    Test p ↔ ∃ a k, 0 < a ∧ k ∣ p+a ∧ 4*a ∣ p+k := by
  constructor
  · rintro ⟨g,k,hg,⟨h,eh⟩,⟨a,ea⟩⟩
    have pa : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | pa
      · have : k = 0 := by simp at ea; omega
        subst this; simp at eh
      · exact pa
    refine ⟨a,k,pa,(Nat.dvd_add_right (dvd_refl k)).mp ⟨h*a,?_⟩,⟨g,by rw [ea]; ring⟩⟩
    calc
      _ = (p+k)+a := by ring
      _ = (4*g+1)*a := by rw [ea]; ring
      _ = _ := by rw [eh]; ring
  · rintro ⟨a,k,ha,dk,da⟩
    refine test_of_mutual ha ?_ dk da
    have dp : Nat.gcd k a ∣ p :=
      (Nat.dvd_add_left (Nat.gcd_dvd_right k a)).mp ((Nat.gcd_dvd_left k a).trans dk)
    rcases (Nat.dvd_prime hp).mp dp with e | e
    · exact e
    exfalso
    obtain ⟨k',rfl⟩ : p ∣ k := e ▸ Nat.gcd_dvd_left k a
    obtain ⟨a',rfl⟩ : p ∣ a := e ▸ Nat.gcd_dvd_right _ a
    have pp := hp.pos
    have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
    have d1 : k' ∣ 1+a' := Nat.dvd_of_mul_dvd_mul_left pp (by rw [mul_add,mul_one]; exact dk)
    have d2 : 4*a' ∣ 1+k' := Nat.dvd_of_mul_dvd_mul_left pp
      (by rw [mul_add,mul_one,← mul_assoc,mul_comm p 4,mul_assoc]; exact da)
    have l1 := Nat.le_of_dvd (by omega) d1
    have l2 := Nat.le_of_dvd (by omega) d2
    omega

/-- The classical family n = 4Abc − b − c, with two multiples of n. -/
theorem rep_of_cubic_four {n A b c : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (e : 4*A*b*c = n+b+c) : Represents n (A*b*c) (n*(A*b)) (n*(A*c)) := by
  have hA : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; simp at e; omega)
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  calc
    _ = n*n*A*A*b*c*(4*A*b*c) := by ring
    _ = n*n*A*A*b*c*(n+b+c) := by rw [e]
    _ = _ := by ring

/-- One cubic, two ways to use it. -/
theorem solvable_of_cubic {n H b c : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (e : H*b*c = n+b+c) (m : 4 ∣ H ∨ H*b % 4 = 1) : Solvable n := by
  rcases m with ⟨A,rfl⟩ | m
  · exact ⟨_,_,_,rep_of_cubic_four hn hb hc e⟩
  · exact (test_iff_cubic.mpr ⟨H,b,c,hc,e,m⟩).solvable hn

/-- A divisor of n+b that is −1 modulo 4b gives two multiples of n. -/
theorem rep_of_shift {n b d : ℕ} (hn : 0 < n) (hb : 0 < b) (dd : d ∣ n+b)
    (r : 4*b ∣ d+1) : ∃ x y z, Represents n x (n*y) (n*z) := by
  obtain ⟨c,ec⟩ := dd
  obtain ⟨A,eA⟩ := r
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at ec; omega)
  refine ⟨_,_,_,rep_of_cubic_four (A := A) hn hb hc ?_⟩
  calc
    _ = (4*b*A)*c := by ring
    _ = d*c+c := by rw [← eA]; ring
    _ = _ := by rw [← ec]

/-- When p ≡ 1 mod 4b one such divisor gives both kinds of solution. -/
theorem both_of_one_mod {p b d : ℕ} (hp : p.Prime) (hb : 0 < b) (one : p % (4*b) = 1)
    (dd : d ∣ p+b) (r : 4*b ∣ d+1) :
    Test p ∧ ∃ x y z, Represents p x (p*y) (p*z) := by
  refine ⟨(test_iff_mutual hp).mpr ⟨b,d,hb,dd,?_⟩,rep_of_shift hp.pos hb dd r⟩
  have m : 4*b ∣ p-1 := one ▸ Nat.dvd_sub_mod p
  have hp1 := hp.pos
  rw [show p+d = (p-1)+(d+1) by omega]
  exact dvd_add m r

/-- Every solution of the cubic has a coordinate at most the cube root of 2n. -/
theorem cubic_min {n h k a : ℕ} (hn : 0 < n) (e : h*k*a = n+k+a) :
    (min h (min k a))^3 ≤ 2*n := by
  set m := min h (min k a)
  rcases Nat.lt_or_ge m 2 with lt | ge
  · have : m^3 ≤ 1 := by interval_cases m <;> simp
    omega
  have h2 : 2 ≤ h := le_trans ge (min_le_left _ _)
  have k2 : 2 ≤ k := le_trans ge (le_trans (min_le_right _ _) (min_le_left _ _))
  have a2 : 2 ≤ a := le_trans ge (le_trans (min_le_right _ _) (min_le_right _ _))
  have cube : m^3 ≤ h*k*a := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (min_le_left _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have s : k+a ≤ k*a := by nlinarith
  have t : 2*(k*a) ≤ h*(k*a) := Nat.mul_le_mul_right _ h2
  have u : h*k*a = h*(k*a) := by ring
  omega

/-- The same test for any numerator m. -/
theorem general {m n g k : ℕ} (hm : 0 < m) (hn : 0 < n) (hg : 0 < g)
    (hk : k ∣ m*g+1) (hd : m*g ∣ n+k) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m*x*y*z = n*(y*z+x*z+x*y) := by
  obtain ⟨h,eh⟩ := hk
  obtain ⟨a,ea⟩ := hd
  have mg : 0 < m*g := Nat.mul_pos hm hg
  have ph : 0 < h := Nat.pos_of_mul_pos_left (show 0 < k*h by omega)
  have pa : 0 < a := Nat.pos_of_mul_pos_left (show 0 < m*g*a by omega)
  have big : m*g*(h*a) = h*n+m*g+1 := by
    calc
      _ = h*(m*g*a) := by ring
      _ = h*n+k*h := by rw [← ea]; ring
      _ = _ := by rw [← eh]; ring
  have two : 2 ≤ h*a := by
    by_contra! lt
    have := Nat.mul_le_mul_left (m*g) (show h*a ≤ 1 by omega)
    omega
  obtain ⟨c,next⟩ : ∃ c, c+1 = h*a := ⟨h*a-1,by omega⟩
  have key : m*g*c = h*n+1 := by
    have : m*g*(c+1) = m*g*c+m*g := by ring
    rw [next] at this
    omega
  have pc : 0 < c := by omega
  refine ⟨g*a,g*a*c,n*(g*c),by positivity,by positivity,by positivity,?_⟩
  calc
    _ = n*(g*g*a*c)*(a*(m*g*c)) := by ring
    _ = n*(g*g*a*c)*(n*(h*a)+a) := by rw [key]; ring
    _ = n*(g*g*a*c)*(n*(c+1)+a) := by rw [next]
    _ = _ := by ring

/-- Optional: coprimality cannot be dropped for composite n. -/
theorem mutual_nine : (∃ a k, 0 < a ∧ k ∣ 9+a ∧ 4*a ∣ 9+k) ∧ ¬Test 9 := by
  refine ⟨⟨3,3,by norm_num,by norm_num,by norm_num⟩,?_⟩
  rintro ⟨g,k,hg,hk,⟨j,ej⟩⟩
  have kpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have kle := Nat.le_of_dvd (by omega) hk
  rcases Nat.lt_or_ge j 2 with lt | ge
  · interval_cases j
    · omega
    · have d : k ∣ 10 := by
        have : k ∣ k+10 := by rw [show k+10 = 4*g+1 by omega]; exact hk
        exact (Nat.dvd_add_right (dvd_refl k)).mp this
      have := Nat.le_of_dvd (by norm_num) d
      interval_cases k <;> omega
  · have := Nat.mul_le_mul_left (4*g) ge
    have g2 : g ≤ 2 := by omega
    interval_cases g <;> interval_cases k <;> omega

end ErdosStraus.Nested
