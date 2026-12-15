import ErdosStraus.TowerDensity
import ErdosStraus.TowerExample

open ErdosStraus ErdosStraus.Tower Filter
open scoped Topology

#print axioms Towers.solvable
#print axioms prime_identity
#print axioms power_identity
#print axioms Data.represents
#print axioms Choice.earlier
#print axioms Choice.recover_a
#print axioms Choice.recover_b
#print axioms Choice.recover
#print axioms of_divisors
#print axioms of_classes
#print axioms missing_supply_rare
#print axioms almost_all
#print axioms progression
#print axioms arbitrarily_large

example (M K : ℕ) :
    Tendsto (fun H => proportion (Nat.primesLE H) (fun p => ¬Towers p M K)) atTop (𝓝 0) :=
  almost_all M K

example (C K : ℕ) : ∃ p, p.Prime ∧ C < p ∧ p ≡ 1 [MOD 840] ∧
    Towers p 4 (K+1) ∧ ∀ n : ℕ, 0 < n → Solvable (p^n) := by
  obtain ⟨p,hp,lt,mod,t⟩ := arbitrarily_large (by decide : 0 < 840) (Nat.coprime_one_left _)
    4 (K+1) C
  exact ⟨p,hp,lt,mod,t,fun n hn => t.solvable (by decide) (Nat.succ_pos _) hn⟩

#print axioms Example.all_exponents
