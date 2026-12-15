module

public import ErdosStraus.PrimePairs
public import ErdosStraus.Five

/-! Relative prime density for any fixed delay B and number K of disjoint pairs.
All limits below are taken over the height H. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

/-- A modulus for the finite exclusion tests. Any common multiple works. -/
@[expose] def DelayModulus (B W : ℕ) : Prop :=
  0 < W ∧ 840 ∣ W ∧ ∀ t : ℕ, 0 < t → t ≤ B → 4*t-1 ∣ W

/-- Reduced residues for which all tests through B fail. -/
@[expose] def delayClasses (B W : ℕ) : Finset ℕ := by
  classical
  exact (range W).filter fun a => a.Coprime W ∧ a%840 = 1 ∧
    ∀ t : ℕ, 0 < t → t ≤ B → ¬SplitHit a t

/-- The cutoff in the note can be taken to be the least common multiple. -/
@[expose] def delayPeriod (B : ℕ) : ℕ := Nat.lcm 840 ((Icc 1 B).lcm (fun t => 4*t-1))

theorem delayPeriod_valid (B : ℕ) : DelayModulus B (delayPeriod B) := by
  refine ⟨Nat.lcm_pos (by decide) ?_,Nat.dvd_lcm_left _ _,?_⟩
  · apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨t,mem,eq⟩ := Finset.lcm_eq_zero_iff.mp h
    have := (mem_Icc.mp mem).1
    omega
  · intro t ht le
    unfold delayPeriod
    apply dvd_trans _ (Nat.dvd_lcm_right _ _)
    exact Finset.dvd_lcm (f := fun j : ℕ => 4*j-1) (mem_Icc.mpr ⟨ht,le⟩)

theorem one_in_delayClasses {B W : ℕ} (h : DelayModulus B W) : 1 ∈ delayClasses B W := by
  have big := Nat.le_of_dvd h.1 h.2.1
  simp only [delayClasses,mem_filter,mem_range]
  exact ⟨by omega,Nat.coprime_one_left _,by decide,
    fun t ht _ => no_split_at_one ht (Nat.mod_eq_of_lt (by omega))⟩

private theorem split_mod {p t W : ℕ} (dv : 4*t-1 ∣ W) :
    SplitHit (p%W) t ↔ SplitHit p t := by
  have eq : p%W ≡ p [MOD 4*t-1] := Nat.mod_mod_of_dvd p dv
  have step (d : ℕ) := (eq.add_right (4*d)).dvd_iff (dvd_refl _)
  exact ⟨fun ⟨d,m,h,hit⟩ => ⟨d,m,h,(step d).mp hit⟩,
    fun ⟨d,m,h,hit⟩ => ⟨d,m,h,(step d).mpr hit⟩⟩

theorem mem_delayClasses {B W p : ℕ} (h : DelayModulus B W) (hp : p.Prime) (large : W < p) :
    p%W ∈ delayClasses B W ↔ p%840 = 1 ∧ LateMultiples p B := by
  have co : (p%W).Coprime W := by
    have e : p%W ≡ p [MOD W] := Nat.mod_mod _ _
    rw [Nat.coprime_iff_gcd_eq_one,e.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h.1 large)
  simp only [delayClasses,mem_filter,mem_range,Nat.mod_mod_of_dvd p h.2.1,
    Nat.mod_lt p h.1,true_and,late_multiples_iff hp.pos]
  rw [and_iff_right co]
  refine and_congr_right fun _ => ?_
  constructor
  · intro miss m hd t ht le
    rcases (Nat.dvd_prime hp).mp hd with e|e
    · subst m
      exact no_split_at_one ht (Nat.mod_eq_of_lt (by omega))
    · subst m
      exact fun hit => miss t ht le ((split_mod (h.2.2 t ht le)).mpr hit)
  · exact fun miss t ht le hit =>
      miss p (dvd_refl _) t ht le ((split_mod (h.2.2 t ht le)).mp hit)

/-- A finite union of distinct reduced classes has the sum of their densities. -/
theorem prime_classes_limit {W : ℕ} (pos : 0 < W) (U : Finset ℕ)
    (good : ∀ a ∈ U, a < W ∧ a.Coprime W) :
    Tendsto (fun H => proportion (Nat.primesLE H) (fun p => p%W ∈ U))
      atTop (𝓝 ((U.card : ℝ) / W.totient)) := by
  let : NeZero W := ⟨pos.ne'⟩
  have lim := tendsto_finsetSum
    (f := fun a H => ((primesInClassLE a W H).card : ℝ) / Nat.primeCounting H)
    (a := fun _ => (Nat.totient W : ℝ)⁻¹) U
    (fun a ha => prime_class_proportion (good a ha).2)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at lim
  apply lim.congr'
  filter_upwards with H
  have union : (Nat.primesLE H).filter (fun p => p%W ∈ U) =
      U.biUnion (fun a => primesInClassLE a W H) := by
    ext p
    simp only [primesInClassLE,Nat.primesLE_eq_filter_Ioc_zero,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨iv,hp⟩,mem⟩
      exact ⟨p%W,mem,iv,hp,(Nat.mod_mod p W).symm⟩
    · rintro ⟨a,ha,iv,hp,eq⟩
      have e : p%W = a := Eq.trans eq (Nat.mod_eq_of_lt (good a ha).1)
      exact ⟨⟨iv,hp⟩,e.symm ▸ ha⟩
  have dis : (↑U : Set ℕ).PairwiseDisjoint (fun a => primesInClassLE a W H) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro p pi pj
    simp only [primesInClassLE,mem_filter] at pi pj
    exact ne ((pi.2.2.symm.trans pj.2.2).eq_of_lt_of_lt (good a ha).1 (good b hb).1)
  rw [proportion_def,union,card_biUnion dis,Nat.cast_sum,Nat.primesLE_card_eq_primeCounting,
    sum_div]

/-- Changing a predicate on a set of primes of density zero preserves its limit. -/
theorem prime_limit_transfer {P R T : ℕ → Prop} {d : ℝ}
    (lim : Tendsto (fun H => proportion (Nat.primesLE H) P) atTop (𝓝 d))
    (small : Tendsto (fun H => proportion (Nat.primesLE H) T) atTop (𝓝 0))
    (eq : ∀ p, p.Prime → ¬ T p → (P p ↔ R p)) :
    Tendsto (fun H => proportion (Nat.primesLE H) R) atTop (𝓝 d) := by
  have low := lim.sub small
  have high := lim.add small
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low high
  · intro H
    apply sub_le_iff_le_add.mpr
    apply proportion_cover
    intro p hp h
    exact or_iff_not_imp_right.mpr fun good => (eq p (Nat.mem_primesLE.mp hp).2 good).mp h
  · intro H
    apply proportion_cover
    intro p hp h
    exact or_iff_not_imp_right.mpr fun good => (eq p (Nat.mem_primesLE.mp hp).2 good).mpr h

theorem delay_density {B W : ℕ} (h : DelayModulus B W) :
    Tendsto (fun H => proportion (Nat.primesLE H) (fun p => p%840 = 1 ∧ LateMultiples p B))
      atTop (𝓝 (((delayClasses B W).card : ℝ) / W.totient)) := by
  have good : ∀ a ∈ delayClasses B W, a < W ∧ a.Coprime W := by
    intro a ha
    simp only [delayClasses,mem_filter,mem_range] at ha
    exact ⟨ha.1,ha.2.1⟩
  exact prime_limit_transfer (prime_classes_limit h.1 _ good)
    (proportion_initial prime_sample_grows W) (fun _ hp gt => mem_delayClasses h hp (not_le.mp gt))

theorem add_pairs_to_delay {B : ℕ} (K : ℕ) {d : ℝ}
    (lim : Tendsto (fun H => proportion (Nat.primesLE H) (fun p => p%840 = 1 ∧ LateMultiples p B))
      atTop (𝓝 d)) : Tendsto (pairedProportion B K) atTop (𝓝 d) := by
  have paired : Tendsto (fun H => proportion (Nat.primesLE H) (fun p => PairedProperty p B K))
      atTop (𝓝 d) := by
    apply prime_limit_transfer lim (missing_pairs_rare B K)
    intro p hp good
    exact ⟨fun ⟨rem,late⟩ => ⟨rem,late,by
      by_contra bad
      exact good ⟨hp,by omega,bad⟩⟩,fun ⟨rem,late,_⟩ => ⟨rem,late⟩⟩
  apply paired.congr'
  filter_upwards with H
  simp only [proportion,Nat.primesLE_card_eq_primeCounting,pairedProportion,pairedPrimesLE]

/-- The exact relative density in Theorem 2. It is independent of K. -/
theorem paired_density (B K : ℕ) :
    Tendsto (pairedProportion B K) atTop
      (𝓝 (((delayClasses B (delayPeriod B)).card : ℝ) / (delayPeriod B).totient)) :=
  add_pairs_to_delay K (delay_density (delayPeriod_valid B))

/-- The simultaneous conditions have the same density as the five exclusions. -/
theorem paired_five_density (K : ℕ) :
    Tendsto (pairedProportion 5 K) atTop (𝓝 (7/2304 : ℝ)) := by
  classical
  apply add_pairs_to_delay
  apply delayed_five_density.congr'
  filter_upwards with H
  rw [proportion_def,Nat.primesLE_card_eq_primeCounting]
  have eq : delayedFiveLE H =
      (Nat.primesLE H).filter (fun p => p%840 = 1 ∧ LateMultiples p 5) := by
    ext p
    simp only [delayedFiveLE,primesInClassLE,Nat.primesLE_eq_filter_Ioc_zero,mem_filter]
    change ((_ ∧ _ ∧ p % 840 = 1) ∧ _) ↔ _
    tauto
  rw [eq]

/-- Among primes 1 modulo 840, adding any fixed K disjoint pairs
to the five exclusions still gives exactly 7/12 in the limit. -/
theorem paired_five_conditional (K : ℕ) :
    Tendsto (fun H : ℕ => ((pairedPrimesLE 5 K H).card : ℝ) / (primesInClassLE 1 840 H).card)
      atTop (𝓝 (7/12 : ℝ)) := by
  have base := prime_class_proportion (show Nat.Coprime 1 840 by decide)
  rw [totient_840] at base
  have ratio := (paired_five_density K).div base (by norm_num)
  rw [show (7/2304 : ℝ) / ((192 : ℕ) : ℝ)⁻¹ = 7/12 by norm_num] at ratio
  apply ratio.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with H h
  have h' : (Nat.primeCounting H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
  exact div_div_div_cancel_right₀ h' _ _

/-- The construction can miss only a density-zero subset of every fixed
reduced progression within 1 modulo 24, even for a prescribed B and K. -/
theorem pairs_in_every_class {a M : ℕ} (pos : 0 < M) (co : a.Coprime M)
    (hm : 24 ∣ M) (ha : a%24 = 1) (B K : ℕ) :
    Tendsto (fun H => proportion (primesInClassLE a M H) (fun p => HasPairs p B K))
      atTop (𝓝 1) := by
  classical
  let : NeZero M := ⟨pos.ne'⟩
  have base := prime_class_proportion co
  have lim : Tendsto (fun H => proportion (Nat.primesLE H)
      (fun p => p ≡ a [MOD M] ∧ HasPairs p B K)) atTop (𝓝 (M.totient : ℝ)⁻¹) := by
    apply prime_limit_transfer (prime_residue_limit pos co) (missing_pairs_rare B K)
    intro p hp good
    refine ⟨fun rem => ⟨rem,?_⟩,And.left⟩
    have h : p%24 = a%24 := rem.of_dvd hm
    exact of_not_not fun bad => good ⟨hp,h.trans ha,bad⟩
  have tot := Nat.totient_pos.mpr pos
  have nonzero : (M.totient : ℝ)⁻¹ ≠ 0 := by positivity
  have ratio := lim.div base nonzero
  rw [div_self nonzero] at ratio
  apply ratio.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with H h
  have h' : (Nat.primeCounting H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
  simp only [Pi.div_apply,proportion_def,Nat.primesLE_card_eq_primeCounting,
    div_div_div_cancel_right₀ h']
  have eq : (Nat.primesLE H).filter (fun p => p ≡ a [MOD M] ∧ HasPairs p B K) =
      (primesInClassLE a M H).filter (fun p => HasPairs p B K) := by
    ext p
    simp only [primesInClassLE,Nat.primesLE_eq_filter_Ioc_zero,mem_filter]
    tauto
  rw [eq]

end ErdosStraus
