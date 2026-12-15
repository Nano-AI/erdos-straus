module

public import ErdosStraus.PairedDensity
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Positive relative prime density forces arbitrarily large finite reciprocal sums.
We use summation by parts and the divergence of the sum over all primes. -/
public section
namespace ErdosStraus
open Finset Filter
open scoped Topology

/-- If the partial sums of g are eventually nonnegative, weighting by 1/i
cannot cost more than the initial partial sum times the initial weight. -/
private theorem reciprocal_comparison (g : ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (partial_nonneg : ∀ j ≥ m, 0 ≤ ∑ i ∈ range j, g i) :
    -((m : ℝ)⁻¹ * ∑ i ∈ range m, g i) ≤ ∑ i ∈ Ico m n, (i : ℝ)⁻¹ * g i := by
  have abel := sum_Ico_by_parts (fun i => (i : ℝ)⁻¹) g hmn
  simp only [smul_eq_mul] at abel
  rw [abel]
  have neg : (∑ i ∈ Ico m (n-1),
      (((i+1 : ℕ) : ℝ)⁻¹ - (i : ℝ)⁻¹) * ∑ k ∈ range (i+1), g k) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have mi := (mem_Ico.mp hi).1
    have ip : (0 : ℝ) < i := by exact_mod_cast hm.trans_le mi
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (inv_anti₀ ip (by exact_mod_cast Nat.le_succ i))) (partial_nonneg _ (by omega))
  have hlast := mul_nonneg (show 0 ≤ ((n-1 : ℕ) : ℝ)⁻¹ by positivity) (partial_nonneg n hmn.le)
  linarith only [neg,hlast]

private theorem prime_reciprocals_large (m : ℕ) (R : ℝ) :
    ∃ n > m, R < ∑ i ∈ Ico m n, (if i.Prime then (i : ℝ)⁻¹ else 0) := by
  let f : ℕ → ℝ := fun i => if i.Prime then (i : ℝ)⁻¹ else 0
  have div : ¬ Summable f := by
    have eq : f = {i | Nat.Prime i}.indicator (fun i => 1 / (i : ℝ)) := by
      funext i
      simp only [Set.indicator_apply,Set.mem_ofPred_eq,one_div,f]
    rw [eq]
    exact not_summable_one_div_on_primes
  have lim := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := f) (fun i => by unfold f; split <;> positivity)).mp div
  obtain ⟨n,gt,big⟩ := ((eventually_gt_atTop m).and
    (lim.eventually (eventually_gt_atTop (R + ∑ i ∈ range m, f i)))).exists
  refine ⟨n,gt,?_⟩
  change R < ∑ i ∈ Ico m n, f i
  rw [sum_Ico_eq_sub _ gt.le]
  exact lt_sub_iff_add_lt.mpr big

/-- For a reduced residue class, prime reciprocal mass above any fixed
threshold is unbounded. The finite set can be chosen in a bounded interval. -/
theorem large_reciprocal_block_ap {a M : ℕ} (pos : 0 < M) (co : a.Coprime M)
    (N : ℕ) (R : ℝ) :
    ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ q ≡ a [MOD M] ∧ N < q) ∧ R < ∑ q ∈ F, (q : ℝ)⁻¹ := by
  let : NeZero M := ⟨pos.ne'⟩
  let c := (Nat.totient M : ℝ)⁻¹ / 2
  have phi := Nat.totient_pos.mpr pos
  have cp : 0 < c := by unfold c; positivity
  have cl : c < (Nat.totient M : ℝ)⁻¹ := half_lt_self (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((prime_class_proportion co).eventually_const_lt cl).and
    (Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)))
  let g : ℕ → ℝ := fun i =>
    (if i.Prime ∧ i ≡ a [MOD M] then 1 else 0) - c * (if i.Prime then 1 else 0)
  let m := max T N + 1
  have partial_nonneg (j : ℕ) (hj : m ≤ j) : 0 ≤ ∑ i ∈ range j, g i := by
    obtain _|j := j
    · unfold m at hj; omega
    have h : (range (j+1)).filter (fun i => i.Prime ∧ i ≡ a [MOD M]) = primesInClassLE a M j := by
      ext i
      simp only [primesInClassLE,mem_filter,mem_range,mem_Ioc]
      exact ⟨fun ⟨lt,hp,congr⟩ => ⟨⟨hp.pos,by omega⟩,hp,congr⟩,
        fun ⟨iv,hp,congr⟩ => ⟨by omega,hp,congr⟩⟩
    simp only [g,sum_sub_distrib,← mul_sum,sum_boole,h,
      ← Nat.primesLE_eq_filter_range,Nat.primesLE_card_eq_primeCounting]
    obtain ⟨low,count⟩ := hT j (by unfold m at hj; omega)
    exact sub_nonneg.mpr ((lt_div_iff₀ (by exact_mod_cast count :
      (0 : ℝ) < j.primeCounting)).mp low).le
  let C := (m : ℝ)⁻¹ * ∑ i ∈ range m, g i
  obtain ⟨n,gt,big⟩ := prime_reciprocals_large m ((R+C)/c)
  refine ⟨(Ico m n).filter (fun i => i.Prime ∧ i ≡ a [MOD M]),?_,?_⟩
  · intro q hq
    obtain ⟨iv,hp,congr⟩ := mem_filter.mp hq
    have := (mem_Ico.mp iv).1
    exact ⟨hp,congr,by unfold m at this; omega⟩
  · have cmp := reciprocal_comparison g (show 0 < m by unfold m; omega) gt partial_nonneg
    change -C ≤ _ at cmp
    have eq : (∑ i ∈ Ico m n, (i : ℝ)⁻¹ * g i) =
        (∑ i ∈ Ico m n, if i.Prime ∧ i ≡ a [MOD M] then (i : ℝ)⁻¹ else 0) -
        c * ∑ i ∈ Ico m n, if i.Prime then (i : ℝ)⁻¹ else 0 := by
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold g
      split_ifs <;> ring
    rw [eq] at cmp
    rw [sum_filter]
    have := (div_lt_iff₀ cp).mp big
    linarith only [cmp,this]

theorem large_reciprocal_block (N : ℕ) (R : ℝ) :
    ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ q % 24 = 23 ∧ N < q) ∧ R < ∑ q ∈ F, (q : ℝ)⁻¹ :=
  large_reciprocal_block_ap (by decide : 0 < 24) (by decide : Nat.Coprime 23 24) N R

end ErdosStraus
