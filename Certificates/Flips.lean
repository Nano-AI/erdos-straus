import ErdosStraus.FlipExample
import ErdosStraus.FlipBoundary

-- Exact equivalence and normal form.
#print axioms ErdosStraus.Flip.targets_iff
#print axioms ErdosStraus.Flip.Hit.normal
#print axioms ErdosStraus.Flip.Normal.product
#print axioms ErdosStraus.Flip.Normal.hit
#print axioms ErdosStraus.Flip.Normal.unique
#print axioms ErdosStraus.Flip.construct

-- The two sharp bounds, including necessity and sufficiency for equality.
#print axioms ErdosStraus.Flip.Normal.scale
#print axioms ErdosStraus.Flip.Normal.boundary
#print axioms ErdosStraus.Flip.Hit.sharp
#print axioms ErdosStraus.Flip.attain
#print axioms ErdosStraus.Flip.Normal.neg_square
#print axioms ErdosStraus.Flip.Weak.sharp
#print axioms ErdosStraus.Flip.attain_weak
#print axioms ErdosStraus.Flip.Example.boundary

-- Arbitrary positive labels. No coprimality required in all_iff.
#print axioms ErdosStraus.Flip.from_diff
#print axioms ErdosStraus.Flip.same_diff
#print axioms ErdosStraus.Flip.opposite_diff
#print axioms ErdosStraus.Flip.rigid_iff
#print axioms ErdosStraus.Flip.shrink
#print axioms ErdosStraus.Flip.target_divisors
#print axioms ErdosStraus.Flip.Rigid.all
#print axioms ErdosStraus.Flip.all_iff

-- The factor tables, their completeness proofs and the two examples.
#print axioms ErdosStraus.Flip.Hit.restrict
#print axioms ErdosStraus.Flip.Cert.row
#print axioms ErdosStraus.Flip.Cert.clear
#print axioms ErdosStraus.Flip.Cert.no_weak
#print axioms ErdosStraus.Flip.Cert.no_flip
#print axioms ErdosStraus.Flip.Cert.strong
#print axioms ErdosStraus.Flip.Cert.integral
#print axioms ErdosStraus.Flip.Example.small
#print axioms ErdosStraus.Flip.Example.isolated
#print axioms ErdosStraus.Flip.Example.isolated_all
