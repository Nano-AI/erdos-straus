import ErdosStraus.JointGallagher
import ErdosStraus.JointSieve

/-!
Finite steps of the analytic argument. The numerical moment bounds,
approximation and prime-character estimate remain explicit hypotheses.
-/

open ErdosStraus.Joint

#print axioms Sequential.expect_average
#print axioms Sequential.Process.mass_lower
#print axioms Sequential.Process.integral_cost
#print axioms Sequential.Process.bad_sign
#print axioms Sequential.Process.survival_sign
#print axioms Sequential.Process.survival_all
#print axioms Sequential.Process.restricted_bound
#print axioms Sequential.Process.first_moment
#print axioms Sequential.Process.lcm_moment
#print axioms Sequential.Sieve.one_step
#print axioms Sequential.Sieve.Estimates.uniform
#print axioms Sequential.Sieve.Estimates.signed
#print axioms Fourier.inversion
#print axioms Fourier.coeff_bound
#print axioms Fourier.sum_error
#print axioms Fourier.supported_mask
#print axioms Fourier.transfer_lower
#print axioms Fourier.transfer_restricted
#print axioms Fourier.transfer_upper
#print axioms Fourier.primitive_injective
#print axioms Fourier.primitive_sum
#print axioms Fourier.corrected_moment
#print axioms Fourier.error_bound_of_primitive
#print axioms Fourier.absent
#print axioms Fourier.inverse_sign
#print axioms Fourier.transfer_either
