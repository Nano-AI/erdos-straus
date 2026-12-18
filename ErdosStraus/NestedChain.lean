module

public import ErdosStraus.Nested
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
Chains. A chain is a triple x, xc, xcd in which each denominator divides
the next, so that 4/n = (1/x)(1 + (1/c)(1 + 1/d)). Cancelling x²c turns
the equation into 4xcd = n(cd+d+1).

Every n that is 3 modulo 4 has a chain. For a prime p that is 1 modulo 4
the last ratio d must equal p, and then c(4x−p) = p+1. So p has a chain
exactly when p+1 has a divisor, or a prime divisor, that is 3 modulo 4.
A chain never contains a multiple of p in its first two places, so it is
a success of the one-divisor test. The prime 73 has no chain.
-/
public section
namespace ErdosStraus.Nested
open Coordinate

private theorem key_of_rep {p x c d : ℕ} (r : Represents p x (x*c) (x*c*d)) :
    4*x*c*d = p*(c*d+d+1) := by
  obtain ⟨hx,hxc,-,e⟩ := r
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hxc)
  calc
    _ = 4*x*(x*c)*(x*c*d) := by ring
    _ = _ := by rw [e]; ring

private theorem rep_of_key {p x c d : ℕ} (hx : 0 < x) (hc : 0 < c) (hd : 0 < d)
    (k : 4*x*c*d = p*(c*d+d+1)) : Represents p x (x*c) (x*c*d) := by
  refine ⟨hx,Nat.mul_pos hx hc,Nat.mul_pos (Nat.mul_pos hx hc) hd,?_⟩
  calc
    _ = x*(x*c)*(4*x*c*d) := by ring
    _ = _ := by rw [k]; ring

/-- In a chain for a prime 1 mod 4 the last ratio is p and c(4x−p) = p+1. -/
theorem chain_shape {p x c d : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (r : Represents p x (x*c) (x*c*d)) :
    d = p ∧ 4*x*c = c*p + p + 1 ∧ ¬p ∣ x*c := by
  have k := key_of_rep r
  have hd : 0 < d := Nat.pos_of_mul_pos_left r.2.2.1
  have dp : d ∣ p := by
    have t : d ∣ p*(c*d+d) + p := by rw [← mul_add_one, ← k]; exact dvd_mul_left d _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨c+1,by ring⟩ p)).mp t
  rcases hp.eq_one_or_self_of_dvd d dp with h1 | h1 <;> subst h1
  · exfalso
    have ev : Even (p*(c+2)) := ⟨2*x*c,by linarith⟩
    rcases Nat.even_mul.mp ev with e | e
    · exact Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)) e
    obtain ⟨f,rfl⟩ := (Nat.even_add.mp e).mpr even_two
    have k' : 4*x*f = p*f + p := Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num) (by linarith)
    have fp : f ∣ p := (Nat.dvd_add_right (dvd_mul_left f p)).mp (k' ▸ dvd_mul_left f _)
    rcases hp.eq_one_or_self_of_dvd f fp with h2 | h2 <;> subst h2
    · omega
    · have : 4*x = f+1 := Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
      omega
  · have k' : 4*x*c = c*d+d+1 := Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
    refine ⟨rfl,k',fun h => hp.ne_one (Nat.eq_one_of_dvd_one ?_)⟩
    have t : d ∣ c*d+d+1 := by rw [← k', mul_assoc]; exact dvd_mul_of_dvd_right h 4
    exact (Nat.dvd_add_right (show d ∣ c*d+d from ⟨c+1,by ring⟩)).mp t

/-- A prime 1 mod 4 has a chain exactly when p+1 has a divisor that is 3 mod 4. -/
theorem chain_iff {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    (∃ x c d, Represents p x (x*c) (x*c*d)) ↔ ∃ q, q % 4 = 3 ∧ q ∣ p+1 := by
  constructor
  · rintro ⟨x,c,d,r⟩
    obtain ⟨-,k,-⟩ := chain_shape hp hm r
    have lt : p < 4*x := by
      by_contra! le
      have := Nat.mul_le_mul_right c le
      linarith
    refine ⟨4*x-p,by omega,c,?_⟩
    rw [Nat.sub_mul,k,mul_comm p c]
    omega
  · rintro ⟨q,hq,c,hc⟩
    have pc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
    refine ⟨(p+q)/4,c,p,rep_of_key (by omega) pc hp.pos ?_⟩
    have e : 4*((p+q)/4) = p+q := by omega
    calc
      _ = (4*((p+q)/4))*c*p := by ring
      _ = _ := by rw [e,add_mul,← hc]; ring

private theorem prime_three_mod_four : ∀ q : ℕ, q % 4 = 3 →
    ∃ r, r.Prime ∧ r % 4 = 3 ∧ r ∣ q := by
  refine induction_on_primes (by omega) (by omega) fun r a hr ih hq => ?_
  have tab : ∀ u < 4, ∀ v < 4, u*v % 4 = 3 → u = 3 ∨ v = 3 := by decide
  rw [Nat.mul_mod] at hq
  rcases tab _ (Nat.mod_lt r (by omega)) _ (Nat.mod_lt a (by omega)) hq with h | h
  · exact ⟨r,hr,h,dvd_mul_right r a⟩
  · obtain ⟨s,hs,h3,d⟩ := ih h
    exact ⟨s,hs,h3,d.mul_left r⟩

/-- The same with a prime divisor. -/
theorem chain_iff_prime {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    (∃ x c d, Represents p x (x*c) (x*c*d)) ↔
      ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ p+1 := by
  rw [chain_iff hp hm]
  constructor
  · rintro ⟨q,hq,d⟩
    obtain ⟨r,hr,h3,e⟩ := prime_three_mod_four q hq
    exact ⟨r,hr,h3,e.trans d⟩
  · rintro ⟨q,-,hq,d⟩
    exact ⟨q,hq,d⟩

/-- Numbers 3 mod 4 always have a chain. -/
theorem chain_of_three_mod_four {n : ℕ} (hm : n % 4 = 3) :
    ∃ x c d, Represents n x (x*c) (x*c*d) := by
  refine ⟨(n+1)/4,n+1,n,rep_of_key (by omega) (by omega) (by omega) ?_⟩
  have e : 4*((n+1)/4) = n+1 := by omega
  calc
    _ = (4*((n+1)/4))*(n+1)*n := by ring
    _ = _ := by rw [e]; ring

/-- A chain is a success of the one-divisor test. -/
theorem test_of_chain {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (h : ∃ x c d, Represents p x (x*c) (x*c*d)) : Test p := by
  obtain ⟨x,c,d,r⟩ := h
  exact test_of_rep hp (by omega) r (chain_shape hp hm r).2.2

/-- 73 has solutions but no chain: 74 = 2 · 37. -/
theorem no_chain_73 : ¬∃ x c d, Represents 73 x (x*c) (x*c*d) := by
  rw [chain_iff (by norm_num) (by norm_num)]
  rintro ⟨q,hq,d⟩
  have := Nat.le_of_dvd (by norm_num) d
  interval_cases q <;> omega

end ErdosStraus.Nested
