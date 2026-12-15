import ErdosStraus.PointwiseExistence

/-!
The elementary three-term count and its uniform version summed over
all numerators. The algorithm's expected bit complexity, the analytic
alternative and the longer-sum estimates are separate paper arguments.
-/
open ErdosStraus.Pointwise

#print axioms exists_row
#print axioms Row.has_indices
#print axioms Indices.cubic
#print axioms Indices.quintic
#print axioms Indices.cutoff
#print axioms divisors_pow_le
#print axioms envelope_pow_le
#print axioms Pattern.recoverAYZ
#print axioms Pattern.steps
#print axioms Steps.determinant_dvd
#print axioms Large.z_lt
#print axioms Steps.same
#print axioms Steps.volume
#print axioms Label.unique
#print axioms records_exists
#print axioms count_le
#print axioms finite_solutions
#print axioms height_power
#print axioms square_root_bound
#print axioms scale_bijective
#print axioms allCount_marked
#print axioms allCount_le
#print axioms all_numerators_bound
#print axioms count_marked
#print axioms count_eq_marks
#print axioms solvable_iff_positive
#print axioms solvable_iff_common_four
#print axioms conjecture_iff_common_four

/-- The constant depends only on k. There is no upper cutoff on n or m. -/
example (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ m n : ℕ, 0 < m → 0 < n →
      (m * (solutions m n).ncard^2)^k ≤ C*n^(k+1) :=
  square_root_bound hk

example (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      (allSolutions n).ncard^(2*k) ≤ C*n^(k+1) :=
  all_numerators_bound hk
