module

public import ErdosStraus
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Fix one of the two denominators divisible by p to be p*t.
The test needs only divisors of t² that are at most t. -/
public section
namespace ErdosStraus

@[expose] def SplitHit (p t : ℕ) : Prop :=
  ∃ d m : ℕ, d*m = t^2 ∧ (4*t-1) ∣ p+4*d

-- Exchange the factors of t² via 16t² = 1 modulo 4t−1.
private theorem split_flip {p t d m : ℕ} (ht : 0 < t) (eq : d*m = t^2) :
    (4*t-1) ∣ p+4*d ↔ (4*t-1) ∣ 4*p*m+1 := by
  let q := 4*t-1
  have hq : q+1 = 4*t := by unfold q; omega
  have h : q*(q+2)+1 = 16*(d*m) := by
    rw [eq]
    calc
      _ = (q+1)^2 := by ring
      _ = _ := by rw [hq]; ring
  constructor
  · intro hd
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right q (q+2))).mpr
    rw [add_assoc,add_comm 1, h, show 4*p*m + 16*(d*m) = (p+4*d)*(4*m) by ring]
    exact Nat.dvd_mul_right_of_dvd hd _
  · intro hm
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right q ((q+2)*p))).mpr
    rw [← mul_assoc q,show p+4*d + q*(q+2)*p = (q*(q+2)+1)*p+4*d by ring,
        h,show 16*(d*m)*p + 4*d = (4*p*m+1)*(4*d) by ring]
    exact Nat.dvd_mul_right_of_dvd hm _

/-- Either d or its complementary factor m is at most t. -/
theorem split_hit_iff_small {p t : ℕ} (ht : 0 < t) :
    SplitHit p t ↔ ∃ r : ℕ, 0 < r ∧ r ≤ t ∧ r ∣ t^2 ∧
      ((4*t-1) ∣ p+4*r ∨ (4*t-1) ∣ 4*p*r+1) := by
  constructor
  · rintro ⟨d,m,eq,h⟩
    have pos : 0 < d*m := by rw [eq]; positivity
    have hd := Nat.pos_of_mul_pos_right pos
    have hm := Nat.pos_of_mul_pos_left pos
    by_cases small : d ≤ t
    · exact ⟨d,hd,small,⟨m,eq.symm⟩,Or.inl h⟩
    · have le : m ≤ t := by
        by_contra! big
        have := Nat.mul_lt_mul_of_lt_of_lt (show t < d by omega) big
        rw [eq,pow_two] at this
        omega
      exact ⟨m,hm,le,⟨d,by rw [mul_comm,eq]⟩,Or.inr ((split_flip ht eq).mp h)⟩
  · rintro ⟨r,_,_,⟨s,eq⟩,h|h⟩
    · exact ⟨r,s,eq.symm,h⟩
    · have e : s*r = t^2 := by rw [mul_comm,← eq]
      exact ⟨s,r,e,(split_flip ht e).mpr h⟩

/-- Reconstruct the triple for the specified factors, retaining the
particular d and m even when several pairs give successful splits. -/
theorem split_from_factors {p t d m : ℕ} (hp : 0 < p) (ht : 0 < t)
    (eq : d*m = t^2) (h : 4*t-1 ∣ p+4*d) :
    ∃ x Z : ℕ, 0 < x ∧ 0 < Z ∧
      (4*t-1)*x = p*t+d ∧ (4*t-1)*Z = p*m+t ∧
      4*x*(p*t)*(p*Z) = p*((p*t)*(p*Z)+x*(p*Z)+x*(p*t)) := by
  let q := 4*t-1
  have hq : q+1 = 4*t := by unfold q; omega
  have pos : 0 < q := by omega
  have dx : q ∣ p*t+d := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right q d)).mpr
    rw [show p*t+d+q*d = p*t+(q+1)*d by ring,hq,
        show p*t+4*t*d = (p+4*d)*t by ring]
    exact Nat.dvd_mul_right_of_dvd h _
  have dz : q ∣ p*m+t := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right q t)).mpr
    rw [show p*m+t+q*t = p*m+(q+1)*t by ring,hq,
        show p*m+4*t*t = p*m+4*t^2 by ring,← eq,
        show p*m+4*(d*m) = (p+4*d)*m by ring]
    exact Nat.dvd_mul_right_of_dvd h _
  obtain ⟨x,hx⟩ := dx
  obtain ⟨Z,hz⟩ := dz
  have xp : 0 < x := Nat.pos_of_mul_pos_left (show 0 < q*x by rw [← hx]; positivity)
  have zp : 0 < Z := Nat.pos_of_mul_pos_left (show 0 < q*Z by rw [← hz]; positivity)
  have aux : d*Z = t*x := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [mul_left_comm q d,mul_left_comm q t,← hz,← hx]
    calc
      _ = p*(d*m)+d*t := by ring
      _ = _ := by rw [eq]; ring
  refine ⟨x,Z,xp,zp,hx.symm,hz.symm,?_⟩
  calc
    _ = p^2*((4*t)*x*Z) := by ring
    _ = p^2*((q*x)*Z + x*Z) := by rw [← hq]; ring
    _ = p^2*(p*t*Z + d*Z + x*Z) := by rw [← hx]; ring
    _ = _ := by rw [aux]; ring

/-- The constructed triple is x, p*t, p*Z with
(4t−1)x = pt+d, (4t−1)Z = pm+t. No ordering is needed. -/
theorem split_values {p t : ℕ} (hp : 0 < p) (ht : 0 < t)
    (hit : SplitHit p t) :
    ∃ x Z d m : ℕ, 0 < x ∧ 0 < Z ∧ d*m = t^2 ∧
      (4*t-1)*x = p*t+d ∧ (4*t-1)*Z = p*m+t ∧
      4*x*(p*t)*(p*Z) = p*((p*t)*(p*Z)+x*(p*Z)+x*(p*t)) := by
  obtain ⟨d,m,eq,h⟩ := hit
  obtain ⟨x,Z,hx,hZ,data⟩ := split_from_factors hp ht eq h
  exact ⟨x,Z,d,m,hx,hZ,eq,data⟩

theorem split_hit_solvable {p t : ℕ} (hp : 0 < p) (ht : 0 < t)
    (hit : SplitHit p t) : Solvable p := by
  obtain ⟨x,Z,_,_,hx,hz,_,_,_,eq⟩ := split_values hp ht hit
  exact ⟨x,p*t,p*Z,hx,by positivity,by positivity,eq⟩

/-- One progression rules out the entire split test for this t. -/
theorem no_split_at_one {p t : ℕ} (ht : 0 < t) (h : p % (4*t-1) = 1) :
    ¬ SplitHit p t := by
  intro hit
  obtain ⟨r,hr,le,_,test⟩ := (split_hit_iff_small ht).mp hit
  have bad : (4*t-1) ∣ 4*r+1 := by
    rcases test with h1 | h2
    · rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h] at h1
      rw [Nat.dvd_iff_mod_eq_zero,add_comm,Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < 4*t-1)]
      exact h1
    · rw [Nat.dvd_iff_mod_eq_zero,mul_comm 4 p,mul_assoc,Nat.add_mod,Nat.mul_mod,h,
          one_mul,Nat.mod_mod,← Nat.add_mod] at h2
      exact Nat.dvd_iff_mod_eq_zero.mpr h2
  obtain ⟨k,hk⟩ := bad
  by_cases h2 : 2 ≤ k
  · have := Nat.mul_le_mul_left (4*t-1) h2
    omega
  have cases : k = 0 ∨ k = 1 := by omega
  rcases cases with rfl | rfl <;> simp at hk
  omega

/-- Force the first successful t by congruences on p. -/
theorem first_split_of_congruences {p T : ℕ} (ht : 0 < T)
    (before : ∀ t, 0 < t → t < T → p % (4*t-1) = 1)
    (atT : (4*T-1) ∣ p+1) :
    SplitHit p T ∧ ∀ t, 0 < t → t < T → ¬ SplitHit p t := by
  constructor
  · refine ⟨T,T,(pow_two T).symm,?_⟩
    rw [show p+4*T = p+1+(4*T-1) by omega]
    exact dvd_add atT (dvd_refl _)
  · exact fun t pos lt => no_split_at_one pos (before t pos lt)

/-- No fixed positive t-window works for all primes, even in the
class 1 modulo 840. This says nothing about the other four tests. -/
theorem arbitrarily_long_split_misses (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧
      ∀ t : ℕ, 0 < t → t ≤ B → ¬ SplitHit p t := by
  obtain ⟨p,hp,lt,eq⟩ := Nat.exists_prime_gt_modEq_one N
    (Nat.ne_of_gt (Nat.factorial_pos (4*B+840)))
  have reduce {d : ℕ} (lo : 1 < d) (hi : d ≤ 4*B+840) : p % d = 1 := by
    have h : p % d = 1 % d := eq.of_dvd (Nat.dvd_factorial (by omega) hi)
    exact h.trans (Nat.mod_eq_of_lt lo)
  refine ⟨p,hp,lt,reduce (by decide) (by omega),?_⟩
  intro t pos le
  exact no_split_at_one pos (reduce (by omega) (by omega))

end ErdosStraus
