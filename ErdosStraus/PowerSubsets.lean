module

public import ErdosStraus.PowerAssemble
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev

/-!
A collection of k odd primes gives 2^k indices. Multiplication by
5 * 3^a makes even the smallest subproduct eligible, including 1.
It is harmless if the collection itself contains 3 or 5.
-/
public section
namespace ErdosStraus.Powers
open Finset
variable {a k B m : ℕ} {s : Finset ℕ}

/-- Chebyshev's bound at powers of two, with no asymptotic notation. -/
theorem enough_primes (ha : 2 ≤ a) : 2^a ≤ (2^a).primeCounting * a := by
  have h : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have l := Chebyshev.pi_ge_of_four_le h
  have t : 1 < ((2^a : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2^a by omega)
  rw [div_le_iff₀ (Real.log_pos t)] at l
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← mul_assoc] at l
  have := le_of_mul_le_mul_right l (Real.log_pos (by norm_num))
  exact_mod_cast this

theorem small_odd_primes (ha : 2 ≤ a) (hk : (k+1)*a ≤ 2^a) :
    ∃ s : Finset ℕ, s.card = k ∧ ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ 2^a := by
  have h := Nat.le_of_mul_le_mul_right (hk.trans (enough_primes ha)) (by omega : 0 < a)
  rw [← Nat.primesLE_card_eq_primeCounting] at h
  have two : 2 ∈ Nat.primesLE (2^a) := Nat.mem_primesLE.mpr
    ⟨Nat.le_self_pow (by omega) _, Nat.prime_two⟩
  rw [← card_erase_add_one two] at h
  obtain ⟨s,sub,sz⟩ := exists_subset_card_eq (Nat.le_of_succ_le_succ h)
  refine ⟨s,sz,fun p mem => ?_⟩
  obtain ⟨ne,sm⟩ := mem_erase.mp (sub mem)
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp sm
  exact ⟨pr,ne,le⟩

private theorem factor_mem {q : ℕ} (hq : q.Prime)
    (pr : ∀ p ∈ s, Nat.Prime p) (d : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  rw [← Nat.primeFactors_prod pr]
  exact Nat.mem_primeFactors.mpr ⟨hq,d,(prod_prime_pos pr).ne'⟩

private theorem index_of_subset (ha : 2 ≤ a)
    (pr : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ 2^a) :
    Index (5*3^a * ∏ p ∈ s, p) := by
  have pos := prod_prime_pos (s := s) fun p e => (pr p e).1
  have big : 5 ≤ 3^a := (by decide : 5 ≤ 3^2).trans (Nat.pow_le_pow_right (by decide) ha)
  have d5 : 5 ∣ 5*3^a * ∏ p ∈ s, p := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have lb := Nat.le_of_dvd (by positivity) d5
  refine ⟨by omega,?_⟩
  intro q hq d
  by_cases three : q = 3
  · exact ⟨5,dvd_mul_of_dvd_right d5 _,by rw [three]; decide,by omega⟩
  have nq : ¬q ∣ 3^a := fun h => three
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h))
  refine ⟨3^a,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,nq,?_⟩
  rcases hq.dvd_mul.mp d with d2|d
  · exact (Nat.le_of_dvd (by decide) d2).trans (by omega)
  rcases hq.dvd_mul.mp d with d|d
  · exact (Nat.le_of_dvd (by decide) ((hq.dvd_mul.mp d).resolve_right nq)).trans big
  have mem := factor_mem hq (s := s) (fun p e => (pr p e).1) d
  exact (pr q mem).2.2.trans (Nat.pow_le_pow_left (by decide) a)

/-- An odd M of controlled size has at least 2^k eligible index divisors. -/
theorem many_indices_sharp (ha : 2 ≤ a) (hk : (k+1)*a ≤ 2^a) :
    ∃ M : ℕ, Odd M ∧ M ≤ 5*3^a*(2^a)^k ∧
      ∃ S : Finset ℕ, S.card = 2^k ∧ ∀ e ∈ S, Index e ∧ e ∣ M := by
  obtain ⟨s,sz,pr⟩ := small_odd_primes ha hk
  let f (u : Finset ℕ) := 5*3^a * ∏ p ∈ u, p
  refine ⟨f s,?_,?_,s.powerset.image f,?_,?_⟩
  · apply Odd.mul ((by decide : Odd 5).mul ((by decide : Odd 3).pow))
    apply Nat.not_even_iff_odd.mp
    intro h
    have mem := factor_mem Nat.prime_two (s := s) (fun p e => (pr p e).1)
      (even_iff_two_dvd.mp h)
    exact (pr 2 mem).2.1 rfl
  · have b : (∏ p ∈ s, p) ≤ (2^a)^k := by
      rw [← sz,← prod_const]
      exact prod_le_prod fun p e => (pr p e).2.2
    exact Nat.mul_le_mul_left _ b
  · have inj : Set.InjOn f ↑s.powerset := by
      intro u hu v hv eq
      have pu := Nat.primeFactors_prod (s := u) (fun p e => (pr p (mem_powerset.mp hu e)).1)
      have pv := Nat.primeFactors_prod (s := v) (fun p e => (pr p (mem_powerset.mp hv e)).1)
      have same := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5*3^a) eq
      exact pu.symm.trans ((congrArg Nat.primeFactors same).trans pv)
    rw [card_image_iff.mpr inj,card_powerset,sz]
  · intro e he
    obtain ⟨u,mem,rfl⟩ := mem_image.mp he
    have sub := mem_powerset.mp mem
    exact ⟨index_of_subset ha (fun p e => pr p (sub e)),
      Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset u s id sub)⟩

theorem many_indices (ha : 2 ≤ a) (hk : (k+1)*a ≤ 2^a) :
    ∃ M : ℕ, Odd M ∧ M ≤ 5*2^((k+2)*a) ∧
      ∃ S : Finset ℕ, S.card = 2^k ∧ ∀ e ∈ S, Index e ∧ e ∣ M := by
  obtain ⟨M,odd,le,idx⟩ := many_indices_sharp ha hk
  refine ⟨M,odd,le.trans ?_,idx⟩
  calc
    _ ≤ 5*(2^2)^a * (2^a)^k := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) a))
    _ = _ := by rw [mul_assoc,← pow_mul,← pow_mul,← pow_add,show 2*a+a*k=(k+2)*a by ring]

end ErdosStraus.Powers
