module

public import Mathlib.NumberTheory.LSeries.WeakPNT

/-! A second-moment argument for a growing collection of finite samples.
Only limits for one test and for two distinct tests at a time are needed. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

/-- Fraction of the finite sample satisfying a predicate. -/
@[expose] def proportion (s : Finset ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ((s.filter P).card : ℝ) / s.card

theorem proportion_def (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    proportion s P = ((s.filter P).card : ℝ) / s.card := by
  unfold proportion
  congr! 4

theorem proportion_nonneg (s : Finset ℕ) (P : ℕ → Prop) : 0 ≤ proportion s P := by
  unfold proportion
  positivity

theorem proportion_congr {s : Finset ℕ} {P R : ℕ → Prop}
    (h : ∀ n ∈ s, P n ↔ R n) : proportion s P = proportion s R := by
  classical
  unfold proportion
  rw [filter_congr h]

theorem proportion_mono {s : Finset ℕ} {P R : ℕ → Prop}
    (h : ∀ n ∈ s, P n → R n) : proportion s P ≤ proportion s R := by
  classical
  unfold proportion
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : s.filter P ⊆ s.filter R := by
    intro n hn
    obtain ⟨mem,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem,h n mem hp⟩
  exact_mod_cast card_le_card sub

theorem proportion_cover {s : Finset ℕ} {P R T : ℕ → Prop}
    (h : ∀ n ∈ s, P n → R n ∨ T n) :
    proportion s P ≤ proportion s R + proportion s T := by
  classical
  unfold proportion
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : s.filter P ⊆ s.filter R ∪ s.filter T := by
    intro n hn
    obtain ⟨mem,hp⟩ := mem_filter.mp hn
    exact mem_union.mpr ((h n mem hp).imp (fun a => mem_filter.mpr ⟨mem,a⟩)
      (fun a => mem_filter.mpr ⟨mem,a⟩))
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem proportion_initial {S : ℕ → Finset ℕ}
    (grows : Tendsto (fun H => (S H).card) atTop atTop) (C : ℕ) :
    Tendsto (fun H => proportion (S H) (fun n => n ≤ C)) atTop (𝓝 0) := by
  classical
  have lim := (tendsto_const_nhds (x := ((C+1 : ℕ) : ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp grows)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun H => proportion_nonneg _ _) ?_
  intro H
  have h : (S H).filter (fun n => n ≤ C) ⊆ range (C+1) :=
    fun _ hn => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hn).2)
  have le := card_le_card h
  rw [card_range] at le
  simp only [Function.comp_apply]
  rw [proportion_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

/-- The set of indices in a finite batch whose tests succeed on n. -/
@[expose] def successful (F : Finset ℕ) (E : ℕ → ℕ → Prop) (n : ℕ) : Finset ℕ := by
  classical
  exact F.filter (fun q => E q n)

namespace Variance
private def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private def avg (s : Finset ℕ) (f : ℕ → ℝ) := (∑ n ∈ s, f n) / s.card

private theorem avg_ind (s : Finset ℕ) (P : ℕ → Prop) :
    avg s (fun n => ind (P n)) = proportion s P := by
  classical
  simp only [avg,ind,proportion,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem avg_sum (s F : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    avg s (fun n => ∑ q ∈ F, f q n) = ∑ q ∈ F, avg s (f q) := by
  unfold avg
  rw [sum_comm,sum_div]

private theorem centered (s : Finset ℕ) (hs : 0 < s.card) (P R : ℕ → Prop) (a b : ℝ) :
    avg s (fun n => (ind (P n) - a) * (ind (R n) - b)) =
      proportion s (fun n => P n ∧ R n) - b * proportion s P - a * proportion s R + a*b := by
  have h (n : ℕ) : (ind (P n) - a) * (ind (R n) - b) =
      ind (P n ∧ R n) - b*ind (P n) - a*ind (R n) + a*b := by
    have eq : ind (P n ∧ R n) = ind (P n)*ind (R n) := by
      by_cases p : P n <;> by_cases r : R n <;> simp [ind,p,r]
    rw [eq]; ring
  have pos : (0 : ℝ) < s.card := by exact_mod_cast hs
  simp only [← avg_ind,avg,h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  field_simp

/-- Limiting frequency and pairwise independence for a finite collection. -/
structure Batch (S : ℕ → Finset ℕ) (E : ℕ → ℕ → Prop) (w : ℕ → ℝ) (F : Finset ℕ) : Prop where
  single : ∀ q ∈ F, Tendsto (fun H => proportion (S H) (E q)) atTop (𝓝 (w q))
  two : ∀ q ∈ F, ∀ r ∈ F, q ≠ r →
    Tendsto (fun H => proportion (S H) (fun n => E q n ∧ E r n)) atTop (𝓝 (w q * w r))

variable {S : ℕ → Finset ℕ} {E : ℕ → ℕ → Prop} {w : ℕ → ℝ} {F : Finset ℕ}

private theorem covariance (grows : Tendsto (fun H => (S H).card) atTop atTop)
    (h : Batch S E w F) (q : ℕ) (hq : q ∈ F) (r : ℕ) (hr : r ∈ F) :
    Tendsto (fun H => avg (S H) (fun n => (ind (E q n) - w q) * (ind (E r n) - w r)))
      atTop (𝓝 (if q = r then w q - (w q)^2 else 0)) := by
  have both : Tendsto (fun H => proportion (S H) (fun n => E q n ∧ E r n))
      atTop (𝓝 (if q = r then w q else w q * w r)) := by
    by_cases e : q = r
    · subst r
      simpa using h.single q hq
    · rw [ite_eq_right e]
      exact h.two q hq r hr e
  have lim := ((both.sub ((h.single q hq).const_mul (w r))).sub
    ((h.single r hr).const_mul (w q))).add_const (w q*w r)
  have eq : (if q = r then w q else w q*w r) - w r*w q - w q*w r + w q*w r =
      (if q = r then w q - (w q)^2 else 0) := by
    split <;> subst_vars <;> ring
  rw [eq] at lim
  apply lim.congr'
  filter_upwards [grows.eventually (eventually_gt_atTop 0)] with H hH
  exact (centered (S H) hH (E q) (E r) _ _).symm

private theorem second_moment (grows : Tendsto (fun H => (S H).card) atTop atTop)
    (h : Batch S E w F) :
    Tendsto (fun H => avg (S H) (fun n => ((successful F E n).card - ∑ q ∈ F, w q)^2))
      atTop (𝓝 (∑ q ∈ F, (w q - (w q)^2))) := by
  classical
  let f (q r n : ℕ) := (ind (E q n) - w q) * (ind (E r n) - w r)
  have lim := tendsto_finsetSum (f := fun q H => ∑ r ∈ F, avg (S H) (f q r))
    (a := fun q => ∑ r ∈ F, if q = r then w q - (w q)^2 else 0) F
    (fun q hq => tendsto_finsetSum (f := fun r H => avg (S H) (f q r))
      (a := fun r => if q = r then w q - (w q)^2 else 0) F (covariance grows h q hq))
  have eq : (∑ q ∈ F, ∑ r ∈ F, if q = r then w q - (w q)^2 else 0) =
      ∑ q ∈ F, (w q - (w q)^2) := by
    apply sum_congr rfl
    intro q hq
    simp [hq]
  rw [eq] at lim
  have sub (n : ℕ) : ((successful F E n).card : ℝ) - ∑ q ∈ F, w q =
      ∑ q ∈ F, (ind (E q n) - w q) := by
    simp only [sum_sub_distrib,ind,successful,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply lim.congr'
  filter_upwards with H
  simp only [sub,pow_two,sum_mul_sum,avg_sum,f]

/-- Chebyshev's inequality in the form needed here. There are also finitely many
inputs at or below C where the arithmetic implication need not hold. -/
private theorem rare_bound (s F : Finset ℕ) {P : ℕ → Prop} {K C : ℕ} {μ : ℝ}
    (big : 2*(K:ℝ) < μ) (few : ∀ n, C < n → P n → (successful F E n).card < K) :
    proportion s P ≤ proportion s (fun n => n ≤ C) +
      avg s (fun n => ((successful F E n).card - μ)^2) / (μ/2)^2 := by
  have pos : 0 < μ := lt_of_le_of_lt (by positivity) big
  have cover : ∀ n ∈ s, P n → n ≤ C ∨ (successful F E n).card < K := by
    intro n _ h
    exact or_iff_not_imp_left.mpr fun le => few n (lt_of_not_ge le) h
  refine le_trans (proportion_cover cover) (add_le_add le_rfl ?_)
  rw [← avg_ind,le_div_iff₀ (by positivity)]
  unfold avg
  rw [div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n _
  by_cases lt : (successful F E n).card < K
  · simp only [ind,ite_eq_left lt,one_mul]
    have h : ((successful F E n).card : ℝ) < K := by exact_mod_cast lt
    rw [← neg_sq ((successful F E n).card - μ)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · simp only [ind,ite_eq_right lt,zero_mul]
    exact sq_nonneg _

/-- If arbitrarily large expected counts can be obtained from finite batches
of pairwise independent tests, then a predicate which forces fewer than K hits
outside a finite initial segment has limiting proportion zero. The initial
segment may depend on the entire chosen batch. -/
theorem rare_of_batches (grows : Tendsto (fun H => (S H).card) atTop atTop)
    (E : ℕ → ℕ → Prop) (w : ℕ → ℝ) (K : ℕ) (P : ℕ → Prop)
    (many : ∀ R : ℝ, ∃ F : Finset ℕ, Batch S E w F ∧ R < ∑ q ∈ F, w q ∧
      ∃ C : ℕ, ∀ n, C < n → P n → (successful F E n).card < K) :
    Tendsto (fun H => proportion (S H) P) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun H => hb.trans_le (proportion_nonneg _ _),?_⟩
  intro ε pos
  obtain ⟨F,h,big,C,few⟩ := many (max (2*(K:ℝ)) (4/ε))
  let μ := ∑ q ∈ F, w q
  have hK : 2*(K:ℝ) < μ := lt_of_le_of_lt (le_max_left _ _) big
  have μpos : 0 < μ := lt_of_le_of_lt (by positivity) hK
  have hε : 4 < μ*ε := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) big)
  have v : (∑ q ∈ F, (w q - (w q)^2)) ≤ μ :=
    sum_le_sum (fun _ _ => sub_le_self _ (sq_nonneg _))
  have lim := (proportion_initial grows C).add ((second_moment grows h).div_const ((μ/2)^2))
  have small : 0 + (∑ q ∈ F, (w q - (w q)^2)) / (μ/2)^2 < ε := by
    rw [zero_add,div_lt_iff₀ (by positivity)]
    exact v.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hε μpos])
  filter_upwards [lim.eventually_lt_const small] with H hH
  exact lt_of_le_of_lt (rare_bound (S H) F hK few) hH

end Variance
end ErdosStraus
