module

public import ErdosStraus.Adjacent
import Mathlib.Data.Nat.Prime.Factorial

/-! The exact prime density of any fixed pattern of outcomes in the two
branches. Even requiring arbitrarily many disjoint pairs (fixed before the
limit) does not change this density. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

/-- Record both tests separately, so that even simultaneous hits are preserved. -/
@[expose] def SamePrefix (B p a : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ B →
    (SplitHit p s ↔ SplitHit a s) ∧ (ProductStep p s ↔ ProductStep a s)

theorem SamePrefix.hit {B p a s : ℕ} (h : SamePrefix B p a) (hs : 0 < s) (le : s ≤ B) :
    AdjacentHit p s ↔ AdjacentHit a s :=
  or_congr (h s hs le).1 (h s hs le).2

/-- Any common multiple of the relevant moduli and 840 can be used. -/
@[expose] def PrefixModulus (B W : ℕ) : Prop :=
  0 < W ∧ 840 ∣ W ∧ ∀ s, 0 < s → s ≤ B → 4*s-1 ∣ W ∧ 4*s ∣ W

theorem factorial_prefix (B : ℕ) : PrefixModulus B (max 7 (4*B)).factorial := by
  refine ⟨Nat.factorial_pos _,dvd_trans (by decide : 840 ∣ Nat.factorial 7)
    (Nat.factorial_dvd_factorial (by omega)),?_⟩
  intro s hs le
  exact ⟨Nat.dvd_factorial (by omega) (by omega),Nat.dvd_factorial (by omega) (by omega)⟩

theorem prefix_mod {B W p a : ℕ} (hw : PrefixModulus B W) (rem : p ≡ a [MOD W]) :
    SamePrefix B p a := by
  intro s hs le
  obtain ⟨l,r⟩ := hw.2.2 s hs le
  have left (d : ℕ) := ((rem.of_dvd l).add_right (4*d)).dvd_iff (dvd_refl _)
  have right (q : ℕ) := ((rem.of_dvd r).add_right q).dvd_iff (dvd_refl _)
  exact ⟨⟨fun ⟨d,m,h,t⟩ => ⟨d,m,h,(left d).mp t⟩,
           fun ⟨d,m,h,t⟩ => ⟨d,m,h,(left d).mpr t⟩⟩,
         ⟨fun ⟨D,h,q,d,t⟩ => ⟨D,h,q,d,(right q).mp t⟩,
           fun ⟨D,h,q,d,t⟩ => ⟨D,h,q,d,(right q).mpr t⟩⟩⟩

@[expose] def prefixClasses (W : ℕ) (P : ℕ → Prop) : Finset ℕ := by
  classical
  exact (range W).filter fun a => a.Coprime W ∧ a%840 = 1 ∧ P a

private theorem prefix_mem {B W p : ℕ} {P : ℕ → Prop} (hw : PrefixModulus B W)
    (test : ∀ a b, SamePrefix B a b → (P a ↔ P b)) (cop : p.Coprime W) :
    p%W ∈ prefixClasses W P ↔ p%840 = 1 ∧ P p := by
  have rem := Nat.mod_modEq p W
  have co : (p%W).Coprime W := by
    rw [Nat.coprime_iff_gcd_eq_one,rem.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    exact cop
  simp only [prefixClasses,mem_filter,mem_range,Nat.mod_lt p hw.1,true_and,
    Nat.mod_mod_of_dvd p hw.2.1,test _ _ (prefix_mod hw rem)]
  rw [and_iff_right co]

/-- The same formula works for all K and for every property P determined
by the first B outcomes of the two tests. The denominator counts all primes. -/
theorem prefix_density {B W : ℕ} {P : ℕ → Prop} (hw : PrefixModulus B W)
    (test : ∀ a b, SamePrefix B a b → (P a ↔ P b)) (K : ℕ) :
    Tendsto (fun H => proportion (Nat.primesLE H)
      (fun p => p%840 = 1 ∧ P p ∧ HasPairs p B K)) atTop
      (𝓝 (((prefixClasses W P).card : ℝ) / W.totient)) := by
  have good : ∀ a ∈ prefixClasses W P, a < W ∧ a.Coprime W := by
    intro a ha
    simp only [prefixClasses,mem_filter,mem_range] at ha
    exact ⟨ha.1,ha.2.1⟩
  have base : Tendsto (fun H => proportion (Nat.primesLE H) (fun p => p%840 = 1 ∧ P p))
      atTop (𝓝 (((prefixClasses W P).card : ℝ) / W.totient)) := by
    apply prime_limit_transfer (prime_classes_limit hw.1 _ good)
      (proportion_initial prime_sample_grows W)
    intro p hp gt
    exact prefix_mem hw test (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hw.1 (not_le.mp gt)))
  apply prime_limit_transfer base (missing_pairs_rare B K)
  intro p hp ok
  exact ⟨fun ⟨one,t⟩ => ⟨one,t,of_not_not fun bad => ok ⟨hp,by omega,bad⟩⟩,
    fun ⟨one,t,_⟩ => ⟨one,t⟩⟩

/-- One example above 4B in class 1 mod 840 suffices for positive density.
The value of the density is independent of the number of later pairs required. -/
theorem prefix_positive {p B : ℕ} {P : ℕ → Prop} (hp : p.Prime) (gt : 4*B < p)
    (one : p%840 = 1) (works : P p) (test : ∀ a b, SamePrefix B a b → (P a ↔ P b)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, Tendsto (fun H => proportion (Nat.primesLE H)
      (fun n => n%840 = 1 ∧ P n ∧ HasPairs n B K)) atTop (𝓝 δ) := by
  have hw := factorial_prefix B
  have co := hp.coprime_factorial_of_lt (show max 7 (4*B) < p by have := hp.two_le; omega)
  have mem := (prefix_mem hw test co).mpr ⟨one,works⟩
  refine ⟨_,?_,prefix_density hw test⟩
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem⟩))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hw.1))

@[expose] def FirstAdjacent (p T : ℕ) : Prop :=
  AdjacentHit p T ∧ ∀ s, 0 < s → s < T → ¬AdjacentHit p s

/-- For every prime 4T−1 above 7 a positive proportion of all primes
first hit at T, even with any fixed number of disjoint pairs beyond T. -/
theorem first_adjacent_density {T : ℕ} (hq : (4*T-1).Prime) (large : 7 < 4*T-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, Tendsto (fun H => proportion (Nat.primesLE H)
      (fun p => p%840 = 1 ∧ FirstAdjacent p T ∧ HasPairs p T K)) atTop (𝓝 δ) := by
  obtain ⟨p,hp,gt,one,_,pair,before,_⟩ := first_adjacent_primes hq large (4*T)
  refine prefix_positive (P := fun n => FirstAdjacent n T) hp gt one
    ⟨.inl pair.1,before⟩ ?_
  intro a b h
  exact and_congr (h.hit (by omega) le_rfl) (forall_congr' fun s =>
    forall_congr' fun hs => forall_congr' fun lt => not_congr (h.hit hs lt.le))

end ErdosStraus
