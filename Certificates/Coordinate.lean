import ErdosStraus.CoordinatePolynomial
import ErdosStraus.CoordinateMany
import ErdosStraus.CoordinateSharp

open ErdosStraus.Coordinate

#print axioms nonmultiple
#print axioms Pair.difference_dvd
#print axioms Pair.offset_rigid
#print axioms Pair.rigid
#print axioms Double.rigid
#print axioms Double.scaled
#print axioms simple_iff_short
#print axioms quadratic_cases
#print axioms quadratic_iff_short
#print axioms negative_of_split
#print axioms Occurs.locally_positive
#print axioms Residues.no_small_multiple
#print axioms Residues.quadratic_iff_outer
#print axioms low_terms
#print axioms square_exclusion
#print axioms many_without_low_terms

example {p H x y z : ℕ} (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (big : 300*H^5 < p) (h : Represents p x y z) :
    AtOne (Quadratic p H) x y z ↔ AtOne (Short p H) x y z :=
  quadratic_iff_short hp hm lo big h

#print axioms Examples.near_boundary
#print axioms Examples.boundary_840
#print axioms Examples.least_nonresidue
#print axioms Examples.obstruction

example (w : ℕ) (hw : Occurs 139819681 w) : ¬ Quadratic 139819681 11 w :=
  Examples.obstruction.2.2.2.2 w hw

#print axioms Vieta.Params.descent
#print axioms residual_of_rep
#print axioms Residues.square_gap
#print axioms Residual.terminal_full
#print axioms Residual.terminal
#print axioms Residual.no_integral
#print axioms Residual.no_half
#print axioms no_small_slope
#print axioms Double.shift_d_large
#print axioms Double.cubic_bound
#print axioms no_two_large
#print axioms recover_digits
#print axioms tail_slope
#print axioms three_iff_outer
#print axioms polynomial_three
#print axioms polynomial_outer
#print axioms Examples.no_three_terms
#print axioms Examples.all_degrees

example : Nat.Prime 139819681 ∧ 139819681%840 = 1 ∧ ErdosStraus.Solvable 139819681 ∧
    ∀ w : ℕ, Occurs 139819681 w → ∀ (f : Polynomial ℤ) (E : ℕ), 0 < E → E ≤ 11 →
      (∀ i : ℕ, i < 3 → (f.coeff i).natAbs ≤ 11) → (E : ℤ)*w ≠ f.eval 139819681 :=
  Examples.all_degrees


#print axioms Sixteen.primes
#print axioms Sixteen.least_nonresidues
#print axioms Sixteen.forced
#print axioms Sixteen.integral
#print axioms Sixteen.nonintegral
