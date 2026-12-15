import ErdosStraus.PlacementUnique
import ErdosStraus.MixedExample
import ErdosStraus.MixedSeparate
import ErdosStraus.MixedDensity
import ErdosStraus.MixedFour

-- Exact normalization, simultaneous placements and the integral variant.
#print axioms ErdosStraus.Placement.extract
#print axioms ErdosStraus.Placement.assemble
#print axioms ErdosStraus.Placement.two_of_rep
#print axioms ErdosStraus.Placement.one_of_rep
#print axioms ErdosStraus.Placement.two_rep
#print axioms ErdosStraus.Placement.one_rep
#print axioms ErdosStraus.Placement.either_iff
#print axioms ErdosStraus.Placement.divisor_iff
#print axioms ErdosStraus.Placement.joint_divisors
#print axioms ErdosStraus.Placement.simultaneous
#print axioms ErdosStraus.Placement.shared_parameters
#print axioms ErdosStraus.Placement.complementary_iff
#print axioms ErdosStraus.Placement.both_four
#print axioms ErdosStraus.Placement.same_pair
#print axioms ErdosStraus.Placement.same_type
#print axioms ErdosStraus.Placement.single_flip
#print axioms ErdosStraus.Placement.complement
#print axioms ErdosStraus.Placement.complement_rev
#print axioms ErdosStraus.Placement.target_sign
#print axioms ErdosStraus.Placement.outside
#print axioms ErdosStraus.Placement.integral_complement_iff

-- Different factorizations with equal product.
#print axioms ErdosStraus.Mixed.Shared.sign
#print axioms ErdosStraus.Mixed.Shared.size
#print axioms ErdosStraus.Mixed.Shared.solvable
#print axioms ErdosStraus.Mixed.relation
#print axioms ErdosStraus.Mixed.normalize
#print axioms ErdosStraus.Mixed.shared_iff
#print axioms ErdosStraus.Mixed.prime_criterion
#print axioms ErdosStraus.Mixed.Row.factor
#print axioms ErdosStraus.Mixed.Row.split
#print axioms ErdosStraus.Mixed.Row.injective
#print axioms ErdosStraus.Mixed.bound
#print axioms ErdosStraus.Mixed.two_thirds
#print axioms ErdosStraus.Mixed.shift_unique
#print axioms ErdosStraus.Mixed.search_iff
#print axioms ErdosStraus.Mixed.search_both
#print axioms ErdosStraus.Mixed.findShared_iff
#print axioms ErdosStraus.Mixed.Example.small
#print axioms ErdosStraus.Mixed.Example.large
#print axioms ErdosStraus.Mixed.Example.no_common_pair
#print axioms ErdosStraus.Mixed.Example.no_shared
#print axioms ErdosStraus.Mixed.Example.separate

-- An arbitrary prescribed pair of truth sets on a common list of products.
#print axioms ErdosStraus.Mixed.shared_both
#print axioms ErdosStraus.Mixed.two_iff
#print axioms ErdosStraus.Mixed.one_iff
#print axioms ErdosStraus.Mixed.neither
#print axioms ErdosStraus.Mixed.Seed.rel
#print axioms ErdosStraus.Mixed.Seed.shared
#print axioms ErdosStraus.Mixed.Seed.coprime_plus
#print axioms ErdosStraus.Mixed.Seed.exists_family
#print axioms ErdosStraus.Mixed.Seed.Solo.two_only
#print axioms ErdosStraus.Mixed.Seed.Solo.one_only
#print axioms ErdosStraus.Mixed.Seed.local_class
#print axioms ErdosStraus.Mixed.Seed.Request.exact
#print axioms ErdosStraus.Mixed.Seed.Labelled.crt
#print axioms ErdosStraus.Mixed.Seed.patterns
#print axioms ErdosStraus.Mixed.Atom.realized
#print axioms ErdosStraus.Mixed.Atom.separate
#print axioms ErdosStraus.Mixed.Seed.packed_patterns
#print axioms ErdosStraus.Tower.Towers.avoid
#print axioms ErdosStraus.Mixed.Seed.mem_pool
#print axioms ErdosStraus.Mixed.Seed.Joint.solvable
#print axioms ErdosStraus.Mixed.Seed.pattern_density
#print axioms ErdosStraus.Mixed.Seed.pattern_primes
#print axioms ErdosStraus.Mixed.Example.four
