module

public import ErdosStraus.PairedDensity

/-! The exact limiting proportion of primes 1 mod 840 with no
two-multiple solution at any index from 1 to 5. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

private theorem split_three (p : ℕ) :
    SplitHit p 3 ↔ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 10 := by
  constructor
  · rintro ⟨d,m,eq,h⟩
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
      (show d ∣ 3^2 from ⟨m,eq.symm⟩)
    change 11 ∣ p + 4*3^k at h
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      norm_num at h <;> omega
  · rintro (h|h|h)
    · exact ⟨1,9,rfl,show 11 ∣ p+4 by omega⟩
    · exact ⟨9,1,rfl,show 11 ∣ p+36 by omega⟩
    · exact ⟨3,3,rfl,show 11 ∣ p+12 by omega⟩

private theorem split_five (p : ℕ) :
    SplitHit p 5 ↔ p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18 := by
  constructor
  · rintro ⟨d,m,eq,h⟩
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
      (show d ∣ 5^2 from ⟨m,eq.symm⟩)
    change 19 ∣ p + 4*5^k at h
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      norm_num at h <;> omega
  · rintro (h|h|h)
    · exact ⟨25,1,rfl,show 19 ∣ p+100 by omega⟩
    · exact ⟨1,25,rfl,show 19 ∣ p+4 by omega⟩
    · exact ⟨5,5,rfl,show 19 ∣ p+20 by omega⟩

theorem five_exclusions_iff {p : ℕ} (hp : p.Prime) (rem : p % 840 = 1) :
    LateMultiples p 5 ↔
      ¬(p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 10) ∧
      ¬(p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18) := by
  rw [← split_three,← split_five,late_multiples_iff hp.pos]
  constructor
  · intro h
    exact ⟨h p (dvd_refl p) 3 (by decide) (by decide),h p (dvd_refl p) 5 (by decide) (by decide)⟩
  · rintro ⟨h3,h5⟩ m hd t ht le
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · subst m
      exact no_split_at_one ht (Nat.mod_eq_of_lt (by omega))
    subst m
    have at_one : ∀ j : ℕ, 0 < j → (4*j-1) ∣ 840 → ¬SplitHit p j := by
      intro j hj dv
      apply no_split_at_one hj
      rw [← Nat.mod_mod_of_dvd p dv,rem,Nat.mod_eq_of_lt (by omega)]
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact at_one _ ht (by decide)
    · exact at_one _ ht (by decide)
    · exact h3
    · exact at_one _ ht (by decide)
    · exact h5

-- Each representative is 1+840*i in [0, 840*11*19).
private def goodIndices : Finset ℕ :=
  (range 209).filter fun i =>
    let a := 840*i+1
    a.Coprime 175560 ∧ ¬(a % 11 = 7 ∨ a % 11 = 8 ∨ a % 11 = 10) ∧
      ¬(a % 19 = 14 ∨ a % 19 = 15 ∨ a % 19 = 18)

set_option maxHeartbeats 1200000 in
private theorem goodIndices_card : goodIndices.card = 105 := by decide +kernel

private theorem indices_spec {p : ℕ} (hp : p.Prime) :
    p % 840 = 1 ∧ LateMultiples p 5 ↔
      ∃ i ∈ goodIndices, p ≡ 840*i+1 [MOD 175560] := by
  constructor
  · rintro ⟨rem,late⟩
    let i := (p % 175560) / 840
    have hi : i < 209 := by unfold i; omega
    have eq : p % 175560 = 840*i+1 := by
      have r := Nat.mod_mod_of_dvd p (by decide : 840 ∣ 175560)
      unfold i; omega
    have congr : p ≡ 840*i+1 [MOD 175560] :=
      eq.trans (Nat.mod_eq_of_lt (by omega : 840*i+1 < 175560)).symm
    have co : p.Coprime 175560 := by
      have gt : 840 < p := by have := hp.two_le; omega
      apply hp.coprime_iff_not_dvd.mpr
      rw [show 175560 = 840*11*19 by decide,hp.dvd_mul,hp.dvd_mul]
      simp only [Nat.not_dvd_of_pos_of_lt (by decide : 0 < 840) gt,
        Nat.not_dvd_of_pos_of_lt (by decide : 0 < 11) (by omega : 11 < p),
        Nat.not_dvd_of_pos_of_lt (by decide : 0 < 19) (by omega : 19 < p),or_self,not_false_eq_true]
    have co' : (840*i+1).Coprime 175560 := by
      rw [Nat.coprime_iff_gcd_eq_one,← congr.gcd_eq]; exact co
    have h := (five_exclusions_iff hp rem).mp late
    rw [show p%11 = (840*i+1)%11 from congr.of_dvd (by decide),
      show p%19 = (840*i+1)%19 from congr.of_dvd (by decide)] at h
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,co',h⟩,congr⟩
  · rintro ⟨i,hi,congr⟩
    have rem : p % 840 = 1 := by
      have h : p%840 = (840*i+1)%840 := congr.of_dvd (by decide)
      omega
    refine ⟨rem,(five_exclusions_iff hp rem).mpr ?_⟩
    rw [show p%11 = (840*i+1)%11 from congr.of_dvd (by decide),
      show p%19 = (840*i+1)%19 from congr.of_dvd (by decide)]
    exact (mem_filter.mp hi).2.2

/-- Primes in 1 mod 840 for which both indices exceed 5 in every representation
with two multiples. Existence of a representation is not part of this predicate. -/
@[expose] def delayedFiveLE (H : ℕ) : Finset ℕ := by
  classical
  exact (primesInClassLE 1 840 H).filter (fun p => LateMultiples p 5)

private theorem delayed_count (H : ℕ) :
    (delayedFiveLE H).card = ∑ i ∈ goodIndices, (primesInClassLE (840*i+1) 175560 H).card := by
  classical
  have bound {i : ℕ} (hi : i ∈ goodIndices) : 840*i+1 < 175560 := by
    have := mem_range.mp (mem_filter.mp hi).1
    omega
  have union : delayedFiveLE H =
      goodIndices.biUnion (fun i => primesInClassLE (840*i+1) 175560 H) := by
    ext p
    simp only [delayedFiveLE,primesInClassLE,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨iv,hp,rem⟩,late⟩
      obtain ⟨i,hi,hm⟩ := (indices_spec hp).mp ⟨rem,late⟩
      exact ⟨i,hi,iv,hp,hm⟩
    · rintro ⟨i,hi,iv,hp,hm⟩
      obtain ⟨rem,late⟩ := (indices_spec hp).mpr ⟨i,hi,hm⟩
      exact ⟨⟨iv,hp,rem⟩,late⟩
  rw [union]
  apply card_biUnion
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro p pi pj
  simp only [primesInClassLE,mem_filter] at pi pj
  have eq := (pi.2.2.symm.trans pj.2.2).eq_of_lt_of_lt (bound hi) (bound hj)
  exact ne (by omega)

private theorem totient_840 : Nat.totient 840 = 192 := by
  rw [show 840 = (2^3*3)*(5*7) by decide,Nat.totient_mul (by decide),
    Nat.totient_mul (by decide),Nat.totient_mul (by decide),
    Nat.totient_prime_pow Nat.prime_two (by decide),
    Nat.totient_prime (by decide : Nat.Prime 3),Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 7)]
  decide

private theorem totient_175560 : Nat.totient 175560 = 34560 := by
  rw [show 175560 = 840*(11*19) by decide,Nat.totient_mul (by decide),totient_840,
    Nat.totient_mul (by decide),Nat.totient_prime (by decide : Nat.Prime 11),
    Nat.totient_prime (by decide : Nat.Prime 19)]

/-- The exact relative density among all primes. -/
theorem delayed_five_density :
    Tendsto (fun H : ℕ => ((delayedFiveLE H).card : ℝ) / Nat.primeCounting H)
      atTop (𝓝 (7/2304 : ℝ)) := by
  have lim := tendsto_finsetSum
    (f := fun i H => ((primesInClassLE (840*i+1) 175560 H).card : ℝ) / Nat.primeCounting H)
    (a := fun _ => (Nat.totient 175560 : ℝ)⁻¹) goodIndices
    (fun _ hi => prime_class_proportion (mem_filter.mp hi).2.1)
  rw [sum_const,goodIndices_card,totient_175560] at lim
  have value : (105 : ℕ) • ((34560 : ℕ) : ℝ)⁻¹ = 7/2304 := by norm_num
  rw [value] at lim
  simpa only [delayed_count,Nat.cast_sum,sum_div] using lim

/-- Of the primes 1 modulo 840, a limiting fraction 7/12 have no solution
with two multiples and an index at most five. -/
theorem delayed_five_conditional :
    Tendsto (fun H : ℕ => ((delayedFiveLE H).card : ℝ) / (primesInClassLE 1 840 H).card)
      atTop (𝓝 (7/12 : ℝ)) := by
  have base := prime_class_proportion (show Nat.Coprime 1 840 by decide)
  rw [totient_840] at base
  have ratio := delayed_five_density.div base (by norm_num)
  rw [show (7/2304 : ℝ) / ((192 : ℕ) : ℝ)⁻¹ = 7/12 by norm_num] at ratio
  apply ratio.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with H h
  have h' : (Nat.primeCounting H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
  exact div_div_div_cancel_right₀ h' _ _

end ErdosStraus
