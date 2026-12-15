import ErdosStraus.Interval

/-! The two marking rules, their combination, and the remaining open
condition. These are statements about arithmetic, not GMP or running time. -/
open ErdosStraus ErdosStraus.Batch

#print axioms Batch.Tree.node_iff
#print axioms Batch.Tree.route_eq
#print axioms Batch.generated_iff
#print axioms Batch.ProductMark.shift
#print axioms Batch.ProductMark.complete
#print axioms Batch.ProductMark.unique
#print axioms Batch.productMarkEquiv
#print axioms Batch.SplitMark.realize
#print axioms Batch.SplitMark.recover
#print axioms Batch.SplitMark.unique_row
#print axioms Batch.splitMarkEquiv
#print axioms Batch.typedEquiv
#print axioms Batch.intervalEquiv
#print axioms Batch.solvable_iff_marked
#print axioms Batch.conjecture_iff_intervals
