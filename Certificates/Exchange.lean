import ErdosStraus.ExchangeExample

open ErdosStraus ErdosStraus.Exchange

#print axioms Reached.valid
#print axioms solvable_iff_target
#print axioms component
#print axioms completing_pair
#print axioms checkRow
#print axioms Example.reach_iff
#print axioms Example.count_reached
#print axioms Example.obstruction
#print axioms Example.isolated

example : Nat.Prime 29743561 ∧ 29743561%840 = 1 ∧ Solvable 29743561 ∧
    {v : Pointwise.Triple | Reached 29743561 v}.ncard = 65 ∧
    ¬∃ v : Pointwise.Triple, Reached 29743561 v ∧ Target v :=
  Example.obstruction
