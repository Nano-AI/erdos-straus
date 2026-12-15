module

public import ErdosStraus.CoordinateSquare
public import ErdosStraus.Delayed

/-!
The exclusion at squares is compatible with arbitrarily many strictly
ordered representations. Both conclusions hold at the very same inputs.
-/
public section
namespace ErdosStraus.Coordinate
open scoped NumberTheorySymbols

/-- Given any bounds H, K and A, there is a prime p>A in the class 1
modulo 840 such that p² has more than K representations with distinct
middle entries and no entry of any representation has small low terms.
Primes p witnessing this statement already have a representation. -/
theorem many_without_low_terms (H K A : ℕ) :
    ∃ p : ℕ, p.Prime ∧ A < p ∧ p%840 = 1 ∧ Solvable p ∧ Solvable (p^2) ∧
      (∀ w : ℕ, Occurs (p^2) w → ¬ LowTerms (p^2) H w) ∧
      ∃ y : Fin (K+1) → ℕ, Function.Injective y ∧ ∀ i : Fin (K+1),
        ∃ x z : ℕ, 0 < x ∧ x < y i ∧ y i < z ∧
          4*x*y i*z = p^2*(y i*z+x*z+x*y i) := by
  obtain ⟨p,hp,gt,one,small,t,inj,hits⟩ := many_after_misses (5*H) (K+1) A
  have good : Good (p^2) H := by
    refine ⟨pow_pos hp.pos _,?_⟩
    intro r hr d
    have e := (Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow d)
    obtain rfl := e.resolve_left hr.ne_one
    exact ⟨by omega,fun j hj le => (small j hj le).1⟩
  have sol := split_hit_solvable hp.pos
    (Nat.zero_lt_of_lt (hits 0).1) (hits 0).2.1
  refine ⟨p,hp,gt,one,sol,by rw [pow_two]; exact scale sol hp.pos,
    fun _ o => square_exclusion good o,fun i => p*t i*p,?_,?_⟩
  · intro i j h
    exact inj (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.eq_of_mul_eq_mul_right hp.pos h))
  · intro i
    obtain ⟨_,_,x,z,hx,l,u,g⟩ := hits i
    refine ⟨x*p,z*p,Nat.mul_pos hx hp.pos,Nat.mul_lt_mul_of_pos_right l hp.pos,
      Nat.mul_lt_mul_of_pos_right u hp.pos,?_⟩
    calc
      _ = (4*x*(p*t i)*z)*p^3 := by ring
      _ = _ := by rw [g]; ring

end ErdosStraus.Coordinate
