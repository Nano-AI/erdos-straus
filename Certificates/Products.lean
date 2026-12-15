import ErdosStraus.ProductFirst
import ErdosStraus.ThreeFactors
import ErdosStraus.SixthSupport
import ErdosStraus.ProductTriple
import ErdosStraus.TwoResidues
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStraus.CheckProducts
open Finset Filter
open scoped Topology

private theorem small_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (test : ∀ u ∈ ([1,2,r,2*r,s,2*s,r*s,2*(r*s)] : List ℕ),
      ∀ v ∈ ([1,2,r,2*r,s,2*s,r*s,2*(r*s)] : List ℕ),
        ¬(31 ∣ u+v ∨ 31 ∣ 1+4*u*v)) : ¬ Hit31 (r*s) := by
  have mem {u : ℕ} (du : u ∣ 2*(r*s)) : u ∈ [1,2,r,2*r,s,2*s,r*s,2*(r*s)] := by
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul du
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hj
    rcases (Nat.dvd_prime Nat.prime_two).mp hi with rfl|rfl <;>
      rcases (Nat.dvd_prime hr).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime hs).mp hb with rfl|rfl <;> simp
  rintro ⟨u,v,hu,hv,h⟩
  exact test u (mem hu) v (mem hv) h

private theorem mono {m n : ℕ} (d : m ∣ n) (hit : Hit31 m) : Hit31 n := by
  obtain ⟨u,v,du,dv,w⟩ := hit
  exact ⟨_,_,dvd_trans du (Nat.mul_dvd_mul_left _ d),dvd_trans dv (Nat.mul_dvd_mul_left _ d),w⟩

/-- This prime needs all three occurrences 17,17,331 in the test at shift 31. -/
theorem sharp_three :
    Nat.Prime 765241 ∧ 765241%840 = 1 ∧ Slice 765241 191318 ∧
    ∀ a b : ℕ, (a = 1 ∨ a.Prime) → (b = 1 ∨ b.Prime) → a*b ∣ 95659 → ¬ Hit31 (a*b) := by
  have hp : Nat.Prime 765241 := by norm_num
  have h17 : Nat.Prime 17 := by decide
  have h331 : Nat.Prime 331 := by norm_num
  refine ⟨hp,by decide,(even_shift_thirty_one_iff (m := 95659) hp (by decide) (by decide)).mpr
    ⟨17,17,331,.inr h17,.inr h17,.inr h331,by decide,289,331,by decide⟩,?_⟩
  have bad1 := small_pair h17 h17 (by decide +kernel)
  have bad2 := small_pair h17 h331 (by decide +kernel)
  have cases {r : ℕ} (atom : r = 1 ∨ r.Prime) (dv : r ∣ 95659) : r = 1 ∨ r = 17 ∨ r = 331 := by
    rcases atom with one|pr
    · exact .inl one
    change r ∣ 17*17*331 at dv
    rw [pr.dvd_mul,pr.dvd_mul] at dv
    rcases dv with (ha|ha)|ha
    · exact .inr (.inl (((Nat.dvd_prime h17).mp ha).resolve_left pr.ne_one))
    · exact .inr (.inl (((Nat.dvd_prime h17).mp ha).resolve_left pr.ne_one))
    · exact .inr (.inr (((Nat.dvd_prime h331).mp ha).resolve_left pr.ne_one))
  intro a b ha hb dv hit
  rcases cases ha (dvd_trans (dvd_mul_right _ _) dv) with rfl|rfl|rfl <;>
    rcases cases hb (dvd_trans (dvd_mul_left _ _) dv) with rfl|rfl|rfl <;>
    first | exact bad1 (mono (by decide) hit) | exact bad2 (mono (by decide) hit)
          | exact (by decide : ¬331*331 ∣ 95659) dv

theorem displayed_triple :
    4 / (765241 : ℚ) = 1 / 191318 + 1 / 8846185960 + 1 / 10131790840 :=
  (fractions_iff (n := 765241) (x := 191318) (y := 8846185960) (z := 10131790840)
    (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

/-- The d=26 example has four disjoint reduced classes modulo 104. -/
theorem product_26 :
    Tendsto (fun H => proportion (primesInClassLE 1 4 H) (AtProduct 26)) atTop
      (𝓝 (1/6 : ℝ)) := by
  have hd : 0 < 26 := by decide
  have s : squareStep 26 hd = 26 := by
    obtain ⟨pos,ds⟩ := squareStep_spec hd
    have sd := (squareStep_iff hd 26).mp (by decide)
    have le := Nat.le_of_dvd hd sd
    have check : ∀ s : Fin 27, 0 < s.val → 26 ∣ s.val^2 → s.val = 26 := by decide +kernel
    exact check ⟨squareStep 26 hd,Nat.lt_succ_of_le le⟩ pos ds
  have lim := product_conditional_density hd
  rw [s,show (productShifts 26).card = 4 by decide +kernel,
    show Nat.totient (4*26) = 48 by decide +kernel] at lim
  norm_num at lim
  exact lim

#print axioms index_six_factor_iff
#print axioms no_even_shift_thirty_one_iff
#print axioms even_shift_thirty_one_iff
#print axioms SixthSupport.profiles
#print axioms SixthSupport.size
#print axioms SixthSupport.slice_of_neg_image
#print axioms SixthSupport.prime_profiles
#print axioms SixthSupport.slice_of_five
#print axioms shift_descent
#print axioms shift_divisor_collision
#print axioms shift_residue_inj
#print axioms typeI_residue_card
#print axioms typeI_shift_unique
#print axioms typeI_no_swap
#print axioms squareStep_spec
#print axioms squareStep_iff
#print axioms atProduct_slice
#print axioms product_prime_density
#print axioms product_conditional_density
#print axioms product_rep_exists
#print axioms product_rep_triple
#print axioms typeI_triple_product
#print axioms product_rep_unique
#print axioms typeI_product_unique
#print axioms productTripleEquiv
#print axioms two_residue_iff
#print axioms two_residue_family_iff
#print axioms two_residue_overlap
#print axioms slice_of_typeI_residue
#print axioms slice_of_two_residues
#print axioms two_residue_cases
#print axioms two_residue_below_iff
#print axioms atProduct_step_lt
#print axioms squareStep_split
#print axioms squareStep_eq_iff_squarefree
#print axioms atProduct_iff_two_residues
#print axioms product_residues_exist
#print axioms adjacent_iff
#print axioms product_step_solvable
#print axioms solvable_iff_adjacent
#print axioms conjecture_iff_adjacent
#print axioms no_product_step_at_one
#print axioms first_adjacent_primes
#print axioms unbounded_adjacent_misses
#print axioms factorial_prefix
#print axioms prefix_mod
#print axioms prefix_density
#print axioms prefix_positive
#print axioms first_adjacent_density
#print axioms first_product_primes
#print axioms first_product_density
#print axioms unbounded_product_first
#print axioms sharp_three
#print axioms displayed_triple
#print axioms product_26

end ErdosStraus.CheckProducts
