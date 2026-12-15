module

public import ErdosStraus.PairFilter

/-! Combine the finite search with the reductions to primes and to six
residue classes. The resulting statement still quantifies over all primes. -/
public section
namespace ErdosStraus

/-- A prime outside the six classes already has an elementary solution
or a hit in one of the first two slices. -/
theorem solvable_outside_mordell {p : ℕ} (hp : p.Prime)
    (outside : ¬ MordellClass (p%840)) : Solvable p := by
  rcases hp.eq_two_or_odd with rfl | odd
  · exact even_case 1 (by decide)
  rcases Nat.odd_mod_four_iff.mp odd with hmod | hmod
  · by_cases big : 7 < p
    · by_contra miss
      apply outside
      apply first_two_force_mordell hp big (x := p/4+1) (by omega)
      · intro hit
        exact miss (depth_hit_sound hp.pos (by decide : 0 < 1) (Or.inl hit))
      · intro hit
        exact miss (depth_hit_sound hp.pos (by decide : 0 < 2) (Or.inl hit))
    · have : p = 5 := by have := hp.two_le; omega
      subst p
      exact ⟨2,4,20,by decide,by decide,by decide,by decide⟩
  · rw [show p = 4*(p/4)+3 by omega]
    exact three_mod_four _

/-- The exact remaining target. A round j is in range if the cutoff
inequality has not yet been met at j−1. -/
theorem conjecture_iff_mordell_depth :
    Conjecture ↔ ∀ p : ℕ, p.Prime → MordellClass (p%840) →
      ∃ j : ℕ, 0 < j ∧ (4*j-1)^3 ≤ p^2+(2*p+1)*(4*j-1)+1 ∧ DepthHit p j := by
  rw [conjecture_iff_primes]
  constructor
  · intro all p hp hc
    have hmod : p%4 = 1 := by unfold MordellClass at hc; omega
    have ex : ∃ K : ℕ, DepthBound p K := by
      refine ⟨p,depth_bound_of_cube hp.pos ?_⟩
      have h := Nat.mul_le_mul_left (p^2) hp.pos
      rw [pow_succ p 2]
      omega
    classical
    obtain ⟨j,pos,le,hit⟩ :=
      (solvable_iff_depth hp hmod (Nat.find_spec ex)).mp (all p hp)
    refine ⟨j,pos,?_,hit⟩
    have prev := Nat.find_min ex (show j-1 < Nat.find ex by omega)
    rw [depth_bound_iff_cube,not_lt,show 4*(j-1)+3 = 4*j-1 by omega] at prev
    exact prev
  · intro all p hp
    by_cases hc : MordellClass (p%840)
    · obtain ⟨_,pos,_,hit⟩ := all p hp hc
      exact depth_hit_sound hp.pos pos hit
    · exact solvable_outside_mordell hp hc

end ErdosStraus
