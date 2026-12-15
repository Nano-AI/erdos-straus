module

public import ErdosStraus.PointwiseScale
public import ErdosStraus.Interval
import ErdosStraus.Exhaustive

/-!
The positive-count question. The square-root upper bound allows zero.
Hu's compression makes the missing lower bound equivalent to a condition
on the common divisor of a triple for 1/n.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n : ℕ}

/-- The count of m/n equals the number of triples for 1/n whose common
divisor is a multiple of m. -/
theorem count_marked (hm : 0 < m) (n : ℕ) :
    count m n = {t : Triple | (t,m) ∈ marked n}.ncard := by
  let f : Triple → Triple := fun t => (scale (m,t)).1
  have b := scale_bijective n
  have fbij : Set.BijOn f (solutions m n) {t : Triple | (t,m) ∈ marked n} := by
    constructor
    · exact fun t h => b.mapsTo (show (m,t) ∈ allSolutions n from ⟨hm,h⟩)
    constructor
    · intro t ht u hu e
      exact congrArg Prod.snd (b.injOn (show (m,t) ∈ allSolutions n from ⟨hm,ht⟩)
        (show (m,u) ∈ allSolutions n from ⟨hm,hu⟩) (Prod.ext e rfl))
    · intro u hu
      obtain ⟨⟨a,t⟩,h,e⟩ := b.surjOn (show (u,m) ∈ marked n from hu)
      have ea : a = m := congrArg Prod.snd e
      subst a
      exact ⟨t,h.2,congrArg Prod.fst e⟩
  exact fbij.ncard_eq

theorem solvable_iff_positive (hn : 0 < n) : Solvable n ↔ 0 < count 4 n := by
  rw [count,Set.ncard_pos (finite_solutions (by decide) hn)]
  constructor
  · intro sol
    obtain ⟨x,y,z,h,xy,yz,e⟩ := sorted_solution sol
    exact ⟨(x,y,z),h,xy,yz,e⟩
  · rintro ⟨⟨x,y,z⟩,hx,hxy,hyz,e⟩
    exact ⟨x,y,z,hx,hx.trans_le hxy,(hx.trans_le hxy).trans_le hyz,e⟩

theorem solvable_iff_common_four (hn : 0 < n) :
    Solvable n ↔ ∃ t ∈ solutions 1 n, 4 ∣ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) := by
  have fin : {t : Triple | (t,4) ∈ marked n}.Finite :=
    (finite_solutions (by decide : 0 < 1) hn).subset fun _ h => h.1
  rw [solvable_iff_positive hn,count_marked (by decide : 0 < 4),Set.ncard_pos fin]
  rfl

theorem count_eq_marks {p N : ℕ} (hp : p.Prime) (one : p%4 = 1) (hi : p ≤ 2*N) :
    count 4 p = Nat.card {v : Batch.Marks p // Batch.index v ≤ N} := by
  exact Nat.card_congr (Batch.intervalEquiv hp one hi).symm

/-- This is an equivalence, with the universal lower bound left open. -/
theorem conjecture_iff_common_four :
    Conjecture ↔ ∀ p : ℕ, p.Prime → MordellClass (p%840) →
      ∃ t ∈ solutions 1 p, 4 ∣ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) := by
  rw [conjecture_iff_primes]
  constructor
  · exact fun all p hp _ => (solvable_iff_common_four hp.pos).mp (all p hp)
  · intro h p hp
    by_cases c : MordellClass (p%840)
    · exact (solvable_iff_common_four hp.pos).mpr (h p hp c)
    · exact solvable_outside_mordell hp c

end ErdosStraus.Pointwise
