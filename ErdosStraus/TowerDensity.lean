module

public import ErdosStraus.TowerSupply
public import ErdosStraus.PrimeRare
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

private theorem rare_at {M L v : ℕ} (hl : 0 < L) (hv : L < v)
    (d : ∀ m, 0 < m → m ≤ M → m ∣ L) (K : ℕ) : PrimeRare (fun p => ¬Towers p M K) := by
  let F := (range (v*L)).filter (fun a => a.Coprime (v*L))
  have u := PrimeRare.finite_union F (fun a p => ¬Supply p L v K a)
    (fun a ha => missing_supply_rare hl (hl.trans hv) (mem_filter.mp ha).2 K)
  have small : PrimeRare (fun p => p ≤ v*L) := proportion_initial prime_sample_grows _
  apply PrimeRare.cover small u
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
