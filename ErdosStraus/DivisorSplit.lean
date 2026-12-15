module

public import ErdosStraus.Construction
import Mathlib.Algebra.GCDMonoid.Nat

/-! A test for two multiples at any index, including composite inputs.
Cancelling the common factor of x and n is what makes the split exact. -/
public section
namespace ErdosStraus

/-- Fix the first multiple n*t. No ordering or distinctness is assumed. -/
@[expose] def TwoMultiples (n t : ℕ) : Prop :=
  ∃ x u : ℕ, 0 < x ∧ 0 < u ∧
    4 / (n : ℚ) = 1 / (x : ℚ) + 1 / ((n*t : ℕ) : ℚ) + 1 / ((n*u : ℕ) : ℚ)

/-- After cancellation, x divides t*u. This gives the complementary
factor of t² directly, even if 4*t is larger than n. -/
private theorem split_of_coprime {n x t u : ℕ} (hx : 0 < x) (ht : 0 < t) (hu : 0 < u)
    (co : x.Coprime n) (bal : 4*x*t*u = n*t*u + x*u + x*t) : SplitHit n t := by
  have div : x ∣ n*(t*u) := by
    rw [← mul_assoc]
    apply (Nat.dvd_add_iff_left (dvd_mul_right x u)).mpr
    apply (Nat.dvd_add_iff_left (dvd_mul_right x t)).mpr
    rw [← bal]
    exact ⟨4*t*u, by ring⟩
  obtain ⟨v,hv⟩ := co.dvd_of_dvd_mul_left div
  let q := 4*t-1
  have qt : q+1 = 4*t := by unfold q; omega
  have cross : q*x*u = n*t*u + x*t := by
    have : q*x*u + x*u = 4*x*t*u := by
      calc
        _ = (q+1)*x*u := by ring
        _ = _ := by rw [qt]; ring
    omega
  have le : n*t ≤ q*x := Nat.le_of_mul_le_mul_right (by omega : n*t*u ≤ q*x*u) hu
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  have du : d*u = x*t := by rw [hd,add_mul] at cross; omega
  refine ⟨d,v,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hx
    calc
      x*(d*v) = d*(x*v) := by ring
      _ = d*u*t := by rw [← hv]; ring
      _ = x*t^2 := by rw [du]; ring
  · change q ∣ n+4*d
    apply (Nat.dvd_add_iff_left (dvd_mul_right q n)).mpr
    refine ⟨4*x,?_⟩
    calc
      _ = (q+1)*n + 4*d := by ring
      _ = 4*(n*t+d) := by rw [qt]; ring
      _ = _ := by rw [← hd]; ring

/-- The same index t works at n exactly when it splits at some divisor
of n. For a given solution the divisor n / gcd(x,n) always works. -/
theorem two_multiples_iff_divisor_split {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    TwoMultiples n t ↔ ∃ m : ℕ, m ∣ n ∧ SplitHit m t := by
  constructor
  · rintro ⟨x,u,hx,hu,eq⟩
    have e := (fractions_iff hn hx (Nat.mul_pos hn ht) (Nat.mul_pos hn hu)).mp eq
    have bal : 4*x*t*u = n*t*u + x*u + x*t := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hn)
      calc
        _ = 4*x*(n*t)*(n*u) := by ring
        _ = _ := by rw [e]; ring
    let g := x.gcd n
    have hg : 0 < g := Nat.gcd_pos_of_pos_left n hx
    have gx : x / g * g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x n)
    have gn : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right x n)
    have pos : 0 < x / g := Nat.pos_of_mul_pos_right (by rw [gx]; exact hx : 0 < x/g*g)
    refine ⟨n / g, Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x n),
      split_of_coprime pos ht hu (Nat.coprime_div_gcd_div_gcd hg) ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = 4*(x/g*g)*t*u := by ring
      _ = (n/g*g)*t*u + (x/g*g)*u + (x/g*g)*t := by rw [gx,gn,bal]
      _ = _ := by ring
  · rintro ⟨m,⟨k,rfl⟩,hit⟩
    have hm := Nat.pos_of_mul_pos_right hn
    have hk := Nat.pos_of_mul_pos_left hn
    obtain ⟨x,u,_,_,hx,hu,_,_,_,eq⟩ := split_values hm ht hit
    refine ⟨x*k,u,by positivity,hu,(fractions_iff hn (by positivity) (by positivity)
      (by positivity)).mpr ?_⟩
    calc
      _ = (4*x*(m*t)*(m*u))*k^3 := by ring
      _ = _ := by rw [eq]; ring

/-- At a prime, divisor 1 is impossible, so there is no restriction on t. -/
theorem two_multiples_iff_split {p t : ℕ} (hp : p.Prime) (ht : 0 < t) :
    TwoMultiples p t ↔ SplitHit p t := by
  rw [two_multiples_iff_divisor_split hp.pos ht]
  constructor
  · rintro ⟨m,hd,hit⟩
    rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
    · exact (no_split_at_one ht (Nat.mod_eq_of_lt (by omega)) hit).elim
    · exact hit
  · exact fun hit => ⟨p,dvd_refl _,hit⟩

theorem split_of_two_multiples {p x t u : ℕ} (hp : p.Prime)
    (hx : 0 < x) (ht : 0 < t) (hu : 0 < u)
    (eq : 4 / (p : ℚ) = 1 / (x : ℚ) + 1 / ((p*t : ℕ) : ℚ) + 1 / ((p*u : ℕ) : ℚ)) :
    SplitHit p t :=
  (two_multiples_iff_split hp ht).mp ⟨x,u,hx,hu,eq⟩

/-- Both indices in every such representation exceed the bound. -/
@[expose] def LateMultiples (n B : ℕ) : Prop :=
  ∀ x t u : ℕ, 0 < x → 0 < t → 0 < u →
    4 / (n : ℚ) = 1 / (x : ℚ) + 1 / ((n*t : ℕ) : ℚ) + 1 / ((n*u : ℕ) : ℚ) →
      B < t ∧ B < u

theorem late_multiples_iff {n B : ℕ} (hn : 0 < n) :
    LateMultiples n B ↔ ∀ m : ℕ, m ∣ n → ∀ t : ℕ, 0 < t → t ≤ B → ¬ SplitHit m t := by
  constructor
  · intro late m hd t ht le hit
    obtain ⟨x,u,hx,hu,eq⟩ :=
      (two_multiples_iff_divisor_split hn ht).mpr ⟨m,hd,hit⟩
    exact (Nat.not_lt_of_ge le) (late x t u hx ht hu eq).1
  · intro miss x t u hx ht hu eq
    have lower : ∀ j, 0 < j → TwoMultiples n j → B < j := by
      intro j hj sol
      obtain ⟨m,hd,hit⟩ := (two_multiples_iff_divisor_split hn hj).mp sol
      exact lt_of_not_ge fun le => miss m hd j hj le hit
    exact ⟨lower t ht ⟨x,u,hx,hu,eq⟩,lower u hu ⟨x,t,hx,ht,by rw [eq,add_right_comm]⟩⟩

end ErdosStraus
