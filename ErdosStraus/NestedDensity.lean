module

public import ErdosStraus.Nested
public import ErdosStraus.PrimeRare
public import ErdosStraus.Delayed
public import Mathlib.NumberTheory.SumTwoSquares

/-!
How often the single-divisor test succeeds at a prime, and how late.
A prime q that is 3 modulo 4 and divides p+1, for p 1 modulo 4, gives a
success with g = (p+q)/4 and k = q. Distinct q give distinct g. Primes q
like this have divergent reciprocal sum, so for fixed B and K all primes
1 modulo 4 outside a set of relative density zero have K witnesses above B.
In particular the odd primes failing the test have relative density zero.

No fixed cutoff exists: if p is 1 modulo 4g the test fails at g, and
arbitrarily large primes 1 modulo 840 fail at every g up to B while still
having K witnesses above B.
-/
public section
namespace ErdosStraus.Nested
open Finset Filter

/-- A divisor of p+1 that is 3 modulo 4 gives a success with a = 1. -/
theorem test_of_dvd_succ {p q : ℕ} (hm : p % 4 = 1) (hq : q % 4 = 3) (dv : q ∣ p+1) : Test p :=
  ⟨(p+q)/4,q,by omega,by rw [show 4*((p+q)/4)+1 = p+1+q by omega]; exact dvd_add dv dvd_rfl,
    ⟨1,by omega⟩⟩

/-- If p ≡ 1 modulo 4g the test cannot succeed at g. -/
theorem miss_of_one_mod {p g k : ℕ} (hg : 0 < g) (rem : p % (4*g) = 1)
    (hk : k ∣ 4*g+1) : ¬ 4*g ∣ p+k := by
  intro d
  have e := Nat.div_add_mod p (4*g)
  rw [rem] at e
  generalize p/(4*g) = m at e
  have d1 : 4*g ∣ k+1 :=
    (Nat.dvd_add_right (dvd_mul_right _ m)).mp (by rwa [show 4*g*m+(k+1) = p+k by omega])
  have kle : k ≤ 4*g+1 := Nat.le_of_dvd (by omega) hk
  have e1 : k+1 = 4*g := Nat.eq_of_dvd_of_lt_two_mul (by omega) d1 (by omega)
  have d2 : k ∣ 2 := (Nat.dvd_add_right (dvd_refl k)).mp (by rwa [show k+2 = 4*g+1 by omega])
  have := Nat.le_of_dvd (by omega) d2
  omega

/-- K distinct witnesses, all above B. -/
@[expose] def Rich (p B K : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = K ∧ ∀ g ∈ S, B < g ∧ ∃ k, k ∣ 4*g+1 ∧ 4*g ∣ p+k

theorem Rich.test {p B K : ℕ} (r : Rich p B K) (hK : 0 < K) : Test p := by
  obtain ⟨S,card,h⟩ := r
  obtain ⟨g,mem⟩ := card_pos.mp (card ▸ hK)
  obtain ⟨lt,k,hk,dv⟩ := h g mem
  exact ⟨g,k,by omega,hk,dv⟩

/-- K divisors of p+1, each 3 modulo 4 and above 4B, give K witnesses above B. -/
private theorem rich_of_divisors {p B K : ℕ} (hm : p % 4 = 1) (G : Finset ℕ) (card : G.card = K)
    (h : ∀ q ∈ G, q % 4 = 3 ∧ 4*B < q ∧ q ∣ p+1) : Rich p B K := by
  refine ⟨G.image (fun q => (p+q)/4),?_,?_⟩
  · rw [card_image_of_injOn,card]
    intro q hq r hr e
    have := (h q hq).1
    have := (h r hr).1
    simp only at e
    omega
  · simp only [mem_image]
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨m,gt,dv⟩ := h q hq
    exact ⟨by omega,q,by rw [show 4*((p+q)/4)+1 = p+1+q by omega]; exact dvd_add dv dvd_rfl,
      ⟨1,by omega⟩⟩

/-- For fixed B and K, primes 1 mod 4 without K witnesses above B are rare. -/
theorem rich_almost_all (B K : ℕ) : PrimeRare (fun p => p % 4 = 1 ∧ ¬Rich p B K) := by
  apply Variance.rare_of_batches prime_sample_grows (fun q p => p ≡ q-1 [MOD q])
    (fun q => (q.totient : ℝ)⁻¹) K
  intro R
  obtain ⟨F,ok,mass⟩ := large_reciprocal_block_ap (by decide : 0 < 4)
    (by decide : Nat.Coprime 3 4) (4*B) R
  have unit (q : ℕ) (hq : q ∈ F) : (q-1).Coprime q := by
    obtain ⟨pq,-,gt⟩ := ok q hq
    have := pq.two_le
    exact (pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  refine ⟨F,prime_residue_batch (fun q => q-1) fun q hq => ⟨(ok q hq).1,unit q hq⟩,?_,0,?_⟩
  · refine mass.trans_le (sum_le_sum fun q hq => ?_)
    have pos := Nat.totient_pos.mpr (ok q hq).1.pos
    have le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    exact inv_anti₀ (by positivity) le
  · rintro p - ⟨hm,miss⟩
    refine lt_of_not_ge fun ge => miss ?_
    obtain ⟨G,sub,card⟩ := exists_subset_card_eq ge
    refine rich_of_divisors hm G card fun q hq => ?_
    have h := sub hq
    simp only [successful,mem_filter] at h
    obtain ⟨mem,congr⟩ := h
    obtain ⟨-,mod,gt⟩ := ok q mem
    have mod : q % 4 = 3 := mod
    have e := congr.add_right 1
    rw [show q-1+1 = q by omega] at e
    exact ⟨mod,gt,(e.dvd_iff (dvd_refl _)).mpr (dvd_refl _)⟩

/-- Odd primes failing the test have relative density zero. -/
theorem almost_all : PrimeRare (fun p => p ≠ 2 ∧ ¬Test p) := by
  refine (rich_almost_all 0 1).subset fun p hp ⟨odd,miss⟩ => ⟨?_,fun r => miss (r.test one_pos)⟩
  rcases hp.eq_two_or_odd with e | e
  · exact absurd e odd
  rcases (show p%4 = 3 ∨ p%4 = 1 by omega) with m | m
  · exact absurd (three_mod_four m) miss
  · exact m

/-- No fixed cutoff: arbitrarily large primes 1 mod 840 pass, but only above B. -/
theorem delay (B K N : ℕ) : ∃ p, p.Prime ∧ N < p ∧ p ≡ 1 [MOD 840] ∧ Rich p B K ∧
    ∀ g k, 0 < g → g ≤ B → k ∣ 4*g+1 → ¬ 4*g ∣ p+k := by
  let L := Nat.factorial (4*B+840)
  let R := 4*L-1
  have hl : 0 < L := Nat.factorial_pos _
  have big : 4*B+840 ≤ L := Nat.self_le_factorial _
  have hr : R % 4 = 3 := by unfold R; omega
  have co : L.Coprime R := by
    have cs : R.Coprime (R+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [show R+1 = 4*L by unfold R; omega] at cs
    exact (Nat.coprime_mul_iff_right.mp cs).2.symm
  obtain ⟨p,hp,gt,one,dv⟩ := simultaneous_prime hl (pow_pos (by omega : 0 < R) (2*K))
    (co.pow_right _) N
  have rem {u : ℕ} (lo : 1 < u) (hi : u ≤ 4*B+840) : p%u = 1 := by
    have h : p%u = 1%u := one.of_dvd (Nat.dvd_factorial (by omega) hi)
    exact h.trans (Nat.mod_eq_of_lt lo)
  let q (i : ℕ) := R^(2*i+1)
  have inj : Function.Injective q :=
    (Nat.pow_right_injective (by omega)).comp fun i j (e : 2*i+1 = 2*j+1) => by omega
  refine ⟨p,hp,gt,one.of_dvd (Nat.dvd_factorial (by decide) (by omega)),?_,
    fun g k pos le hk => miss_of_one_mod pos (rem (by omega) (by omega)) hk⟩
  refine rich_of_divisors (rem (by decide) (by omega)) ((range K).image q)
    (by rw [card_image_of_injective _ inj,card_range]) ?_
  simp only [mem_image,mem_range]
  rintro _ ⟨i,lt,rfl⟩
  refine ⟨?_,?_,dvd_trans (pow_dvd_pow R (by omega)) dv⟩
  · unfold q
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (R^2),
      show R^2%4 = 1 by rw [Nat.pow_mod,hr],one_pow,hr]
    decide
  · exact lt_of_lt_of_le (by unfold R; omega) (Nat.le_self_pow (by omega) R)

/-- A number 1 mod 4 that fails the test has (p+1)/2 a sum of two squares. -/
theorem two_squares_of_not_test {p : ℕ} (hm : p % 4 = 1) (h : ¬Test p) :
    ∃ u v : ℕ, (p+1)/2 = u^2 + v^2 := by
  refine Nat.eq_sq_add_sq_iff.mpr fun q mem m => absurd (test_of_dvd_succ hm m ?_) h
  exact (Nat.dvd_of_mem_primeFactors mem).trans ⟨2,by omega⟩

end ErdosStraus.Nested
