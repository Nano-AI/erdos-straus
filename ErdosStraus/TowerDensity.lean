module

public import ErdosStraus.TowerSupply
public import ErdosStraus.ExactDensity

/-!
For any fixed M,K almost every prime works for all exponents at once.
Consequently each reduced progression contains arbitrarily large such
primes. The error estimates are qualitative and M,K stay fixed.
-/
public section
noncomputable section
namespace ErdosStraus.Tower
open Finset Filter
open scoped Topology

private def Rare (P : ℕ → Prop) :=
  Tendsto (fun H => proportion (Nat.primesLE H) P) atTop (𝓝 0)

private theorem cover {P Q R : ℕ → Prop} (q : Rare Q) (r : Rare R)
    (h : ∀ p, p.Prime → P p → Q p ∨ R p) : Rare P := by
  unfold Rare at *
  have lim := q.add r
  rw [zero_add] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => proportion_nonneg _ _) fun _ =>
      proportion_cover fun p hp => h p (Nat.mem_primesLE.mp hp).2

private theorem finite_union (F : Finset ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ r ∈ F, Rare (P r)) : Rare (fun p => ∃ r ∈ F, P r p) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    unfold Rare
    simpa only [notMem_empty,false_and,exists_false,proportion,filter_false,
      card_empty,Nat.cast_zero,zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  | @insert a F _ ih =>
    refine cover (h a (mem_insert_self _ _))
      (ih (fun b hb => h b (mem_insert_of_mem hb))) ?_
    rintro p _ ⟨r,mem,f⟩
    rcases mem_insert.mp mem with rfl | m
    · exact Or.inl f
    · exact Or.inr ⟨r,m,f⟩

private theorem rare_at {M L v : ℕ} (hl : 0 < L) (hv : L < v)
    (d : ∀ m, 0 < m → m ≤ M → m ∣ L) (K : ℕ) : Rare (fun p => ¬Towers p M K) := by
  let F := (range (v*L)).filter (fun a => a.Coprime (v*L))
  have u := finite_union F (fun a p => ¬Supply p L v K a)
    (fun a ha => missing_supply_rare hl (hl.trans hv) (mem_filter.mp ha).2 K)
  have small : Rare (fun p => p ≤ v*L) := proportion_initial prime_sample_grows _
  apply cover small u
  intro p hp bad
  by_cases t : p ≤ v*L
  · exact Or.inl t
  right
  by_contra! no
  apply bad
  refine of_classes hp hl hv d
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.mul_pos (hl.trans hv) hl) (lt_of_not_ge t))) ?_
  exact fun a lt ca => no a (mem_filter.mpr ⟨mem_range.mpr lt,ca⟩)

/-- Exceptional primes have relative density zero. Both M and K are
fixed, while the positive exponent is unrestricted, even after p is fixed. -/
theorem almost_all (M K : ℕ) :
    Tendsto (fun H => proportion (Nat.primesLE H) (fun p => ¬Towers p M K)) atTop (𝓝 0) :=
  rare_at (Nat.factorial_pos M) (Nat.lt_succ_self _) (fun _ hm h => Nat.dvd_factorial hm h) K

/-- The density of any reduced progression among all primes is unchanged
when the simultaneous tower of disjoint representations is required. -/
theorem progression {a W : ℕ} (pos : 0 < W) (ca : a.Coprime W) (M K : ℕ) :
    Tendsto (fun H => proportion (Nat.primesLE H)
      (fun p => p ≡ a [MOD W] ∧ Towers p M K)) atTop (𝓝 (W.totient : ℝ)⁻¹) := by
  apply prime_limit_transfer (prime_residue_limit pos ca) (almost_all M K)
  intro p _ nn
  exact ⟨fun h => ⟨h,not_not.mp nn⟩,And.left⟩

theorem arbitrarily_large {a W : ℕ} (pos : 0 < W) (ca : a.Coprime W) (M K C : ℕ) :
    ∃ p, p.Prime ∧ C < p ∧ p ≡ a [MOD W] ∧ Towers p M K := by
  have h := Nat.totient_pos.mpr pos
  have large : 0 < (W.totient : ℝ)⁻¹ := by positivity
  obtain ⟨b,bl,bh⟩ := exists_between large
  obtain ⟨H,small,big⟩ := (((proportion_initial prime_sample_grows C).eventually_lt_const bl).and
    ((progression pos ca M K).eventually_const_lt bh)).exists
  by_contra! no
  apply (small.trans big).not_ge
  apply proportion_mono
  rintro p inH ⟨rem,t⟩
  exact le_of_not_gt fun gt => no p (Nat.mem_primesLE.mp inH).2 gt rem t

end ErdosStraus.Tower
