import ErdosStraus.DivisorOrbit
import ErdosStraus.ShiftThirtyOne
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStraus.CheckCycles
open Finset

/-- Even when no power of 2 or p reaches -1, both signs can occur. -/
theorem composite_cycle : Slice 2689 676 := by
  apply (slice_iff_short_cycle (r := 2) (a := 2) (m := 454441) (h := 4)
    (by norm_num : Nat.Prime 2689) (by decide : 2 < 15) (by decide)
    (by decide) Nat.prime_two (by decide) (by decide) (by decide) (by decide)).mpr
  refine ⟨1,⟨1,mem_inter.mpr ⟨mem_image.mpr ⟨1,Nat.mem_divisors.mpr
    ⟨one_dvd _,by decide⟩,by decide⟩,mem_image.mpr ⟨0,mem_range.mpr (by decide),by decide⟩⟩⟩,
    ⟨2,mem_inter.mpr ⟨mem_image.mpr ⟨13,Nat.mem_divisors.mpr
    ⟨by decide,by decide⟩,by decide⟩,mem_image.mpr ⟨1,mem_range.mpr (by decide),by decide⟩⟩⟩⟩

/-- At 65,521 the two fifth powers 26 and 25 escape the two sets. -/
theorem two_factors : Slice 65521 16388 := by
  apply (shift_thirty_one_iff (m := 4097) (by norm_num : Nat.Prime 65521)
    (by decide) (by decide)).mpr
  exact ⟨⟨17,by decide +kernel⟩,⟨4097,by decide +kernel⟩⟩

/-- At 30,241 the exceptional values 6 and 26 occur once each and cancel. -/
theorem cancellation :
    fifth31 11 = 6 ∧ fifth31 43 = 26 ∧ fifth31 (11*43) = 1 ∧ ¬Slice 30241 7568 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro hit
  obtain ⟨s,ds,bad⟩ := ((shift_thirty_one_iff (m := 1892) (by norm_num : Nat.Prime 30241)
    (by decide) (by decide)).mp hit).2
  change s ∣ 2^2*(11*43) at ds
  obtain ⟨r,b,dr,db,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ds
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dr
  obtain ⟨t,u,dt,du,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul db
  have cases : ∀ j : Fin 3, ∀ x ∈ ({1,11} : Finset ℕ), ∀ y ∈ ({1,43} : Finset ℕ),
      InE31 (fifth31 (2^j.val*(x*y))) := by decide +kernel
  apply bad
  apply cases ⟨i,by omega⟩ t _ u
  · simpa using (Nat.dvd_prime (by decide : Nat.Prime 43)).mp du
  · simpa using (Nat.dvd_prime (by decide : Nat.Prime 11)).mp dt

private def small : Finset ℕ := {1,2,7,14,967,1934,6769,13538}

private theorem listed {u : ℕ} (du : u ∣ 13538) : u ∈ small := by
  change u ∣ 2*(7*967) at du
  obtain ⟨r,b,hr,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul du
  obtain ⟨s,t,hs,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  rcases (Nat.dvd_prime Nat.prime_two).mp hr with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hs with rfl|rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 967)).mp ht with rfl|rfl <;> decide

/-- If x has just one factor of 2, escaping both sets no longer suffices.
The failure is only for this choice of x. -/
theorem one_factor :
    Nat.Prime 54121 ∧ 4*13538 = 54121+31 ∧ 13538 = 2*6769 ∧ 6769%2 = 1 ∧
    (∃ r, r ∣ 6769 ∧ ¬InQ31 (fifth31 r)) ∧ (∃ s, s ∣ 6769 ∧ ¬InE31 (fifth31 s)) ∧
    ¬ Slice 54121 13538 := by
  have hp : Nat.Prime 54121 := by norm_num
  refine ⟨hp,by decide,by decide,by decide,⟨967,by decide +kernel⟩,⟨7,by decide +kernel⟩,?_⟩
  have check : ∀ u ∈ small, ∀ v ∈ small, ¬(31 ∣ u+v ∨ 31 ∣ 1+4*u*v) := by decide +kernel
  intro hit
  obtain ⟨u,v,hu,hv,h⟩ :=
    (slice_iff_two_tests hp (by decide : 2 < 31) (by decide) (by decide : 4*13538=54121+31)).mp hit
  exact check u (listed hu) v (listed hv) h

#print axioms orbit_runs_bound
#print axioms slice_of_orbit
#print axioms solvable_of_orbit
#print axioms slice_of_orbit_factors
#print axioms solvable_of_orbit_factors
#print axioms orbit_threshold_1201
#print axioms cycle_capacity
#print axioms slice_of_cycle
#print axioms slice_iff_short_cycle
#print axioms index_six_iff
#print axioms no_slice_iff_index_six_primes
#print axioms shift_thirty_one_iff
#print axioms no_shift_thirty_one_iff
#print axioms shift_223_iff
#print axioms composite_cycle
#print axioms two_factors
#print axioms cancellation
#print axioms one_factor

end ErdosStraus.CheckCycles
