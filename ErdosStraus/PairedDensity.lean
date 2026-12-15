module

public import ErdosStraus.PairedTheorem
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-! Lower relative density among primes, with B and K held fixed. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

/-- Count each prime once, regardless of how many pairs it admits. -/
@[expose] def pairedPrimesLE (B K H : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE H).filter (fun p => PairedProperty p B K)

/-- Proportion among all primes up to H. -/
@[expose] def pairedProportion (B K H : ℕ) : ℝ :=
  ((pairedPrimesLE B K H).card : ℝ) / (Nat.primeCounting H : ℝ)

@[expose] def primesInClassLE (a M H : ℕ) :=
  (Ioc 0 H).filter fun p => p.Prime ∧ p ≡ a [MOD M]

private theorem ap_normalized {a M : ℕ} [NeZero M] (ha : a.Coprime M) :
    Tendsto (fun H : ℕ => ((primesInClassLE a M H).card : ℝ) * Real.log H / H)
      atTop (𝓝 (Nat.totient M : ℝ)⁻¹) := by
  simpa only [primesInClassLE, Function.comp_def, Nat.floor_natCast] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem prime_class_proportion {a M : ℕ} [NeZero M] (ha : a.Coprime M) :
    Tendsto (fun H : ℕ => ((primesInClassLE a M H).card : ℝ) / Nat.primeCounting H)
      atTop (𝓝 (Nat.totient M : ℝ)⁻¹) := by
  have total : Tendsto (fun H : ℕ => (Nat.primeCounting H : ℝ) * Real.log H / H)
      atTop (𝓝 1) := by
    simpa only [primesInClassLE,Nat.modEq_one,and_true,← Nat.primesLE_eq_filter_Ioc_zero,
      Nat.primesLE_card_eq_primeCounting,Nat.totient_one,Nat.cast_one,inv_one] using
        ap_normalized (show Nat.Coprime 0 1 by decide)
  have ratio := (ap_normalized ha).div total one_ne_zero
  rw [div_one] at ratio
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop 1] with H hH
  have h : (1 : ℝ) < H := by exact_mod_cast hH
  simp only [Pi.div_apply,div_div_div_cancel_right₀ (zero_lt_one.trans h).ne',
    mul_div_mul_right _ _ (Real.log_pos h).ne']

/-- Any reduced class that works above C contributes its full density.
The finite initial segment contributes zero in the limit. -/
theorem density_of_progression {B K a M C : ℕ} (pos : 0 < M) (ha : a.Coprime M)
    (good : ∀ p : ℕ, p.Prime → C < p → p ≡ a [MOD M] → PairedProperty p B K) :
    (Nat.totient M : ℝ)⁻¹ ≤ liminf (pairedProportion B K) atTop := by
  classical
  let : NeZero M := ⟨pos.ne'⟩
  have count (H : ℕ) : (primesInClassLE a M H).card ≤
      (pairedPrimesLE B K H).card + (primesInClassLE a M C).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p h
    obtain ⟨mem,hp,eq⟩ := mem_filter.mp h
    have hh := mem_Ioc.mp mem
    by_cases gt : C < p
    · exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hh.2,hp⟩,good p hp gt eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.1,le_of_not_gt gt⟩,hp,eq⟩)
  have finite_part := (tendsto_const_nhds (x := ((primesInClassLE a M C).card : ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Nat.tendsto_primeCounting)
  have low := (prime_class_proportion ha).sub finite_part
  rw [sub_zero] at low
  have upper : IsBoundedUnder (· ≤ ·) atTop (pairedProportion B K) := by
    refine ⟨1,?_⟩
    rw [eventually_map]
    refine Eventually.of_forall fun H => ?_
    change pairedProportion B K H ≤ 1
    unfold pairedProportion
    have hc : (pairedPrimesLE B K H).card ≤ Nat.primeCounting H := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card (filter_subset _ _)
    exact div_le_one_of_le₀ (by exact_mod_cast hc) (by positivity)
  rw [← low.liminf_eq]
  apply liminf_le_liminf _ low.isBoundedUnder_ge upper.isCoboundedUnder_ge
  apply Eventually.of_forall
  intro H
  simp only [Function.comp_apply,pairedProportion,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast count H

theorem positive_lower_density (B K : ℕ) :
    0 < liminf (pairedProportion B K) atTop := by
  obtain ⟨a,M,C,pos,co,all⟩ := paired_fractions_in_progression B K
  have bound := density_of_progression pos co (fun p hp gt eq => (all p hp gt eq).2)
  have ht := Nat.totient_pos.mpr pos
  exact lt_of_lt_of_le (by positivity) bound

end ErdosStraus
