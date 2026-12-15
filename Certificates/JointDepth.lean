import ErdosStraus.JointPrimes
import ErdosStraus.CheckRound
import Mathlib.Tactic.NormNum.Prime

/-! Arithmetic certificates for the joint depth argument. Includes both
orders of first success, with primality checked by the Lucas criterion. -/
namespace ErdosStraus.Joint.Check
open CheckRound
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def missI (p r : ℕ) : Bool :=
  (List.range r).all fun s => s == 0 || (List.range (s+1)).all fun D =>
    s % D != 0 || (List.range (2*s+1)).all fun w =>
      (4*s*D+1)%w != 0 || ((p+w)%(4*s) != 0 && (p*w+1)%(4*s) != 0)

private def missII (p t : ℕ) : Bool :=
  (List.range t).all fun s => s == 0 || (List.range (s+1)).all fun e =>
    (s^2)%e != 0 || ((p+4*e)%(4*s-1) != 0 && (4*p*e+1)%(4*s-1) != 0)

private theorem beforeI {p r : ℕ} (h : missI p r = true) :
    ∀ s, 0 < s → s < r → ¬ProductStep p s := by
  simp only [missI,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.and_eq_true,Ne,← Nat.dvd_iff_mod_eq_zero] at h
  rintro s hs lt ⟨D,ds,w,⟨v,hv⟩,dw⟩
  have small := Nat.le_of_dvd hs ds
  have test := ((h s lt).resolve_left hs.ne' D (by omega)).resolve_left (not_not.mpr ds)
  rcases short_factor hs ds hv.symm with sw|sv
  · exact ((test w (by omega)).resolve_left (not_not.mpr ⟨v,hv⟩)).1 dw
  · have dv : v ∣ 4*s*D+1 := ⟨w,hv.trans (mul_comm _ _)⟩
    have inv : 4*s ∣ p*v+1 := by
      have mul := Nat.dvd_mul_right_of_dvd dw v
      rw [add_mul,← hv,← add_assoc,add_comm (p*v),add_assoc] at mul
      exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr mul
    exact ((test v (by omega)).resolve_left (not_not.mpr dv)).2 inv

private theorem beforeII {p t : ℕ} (h : missII p t = true) :
    ∀ s, 0 < s → s < t → ¬SplitHit p s := by
  simp only [missII,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.and_eq_true,Ne,← Nat.dvd_iff_mod_eq_zero] at h
  intro s hs lt hit
  obtain ⟨e,_,le,dv,a⟩ := (split_hit_iff_small hs).mp hit
  have bad := ((h s lt).resolve_left hs.ne' e (by omega)).resolve_left (not_not.mpr dv)
  exact a.elim bad.1 bad.2

private theorem small : Nat.Prime 26786761 :=
  lucas 29 [(2,3),(3,1),(5,1),(7,1),(11,1),(13,1),(223,1)]
    (by norm_num [CheckRound.Primes]) (by decide +kernel)

private theorem large : Nat.Prime 23385443761 :=
  lucas 19 [(2,4),(3,2),(5,1),(7,1),(1699,1),(2731,1)]
    (by norm_num [CheckRound.Primes]) (by decide +kernel)

theorem product_first :
    Nat.Prime 26786761 ∧ 26786761%840 = 1 ∧ FirstSteps 26786761 17 18 ∧
    AtProduct 17 26786761 ∧ PairedAt 26786761 18 :=
  ⟨small,by decide,first_steps small (by decide) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (beforeI (by decide +kernel)) (fun s hs st _ => beforeII (by decide +kernel) s hs st)⟩

theorem split_first :
    Nat.Prime 23385443761 ∧ 23385443761%840 = 1 ∧ FirstSteps 23385443761 53 48 ∧
    AtProduct 53 23385443761 ∧ PairedAt 23385443761 48 :=
  ⟨large,by decide,first_steps large (by decide) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (beforeI (by decide +kernel)) (fun s hs st _ => beforeII (by decide +kernel) s hs st)⟩

private theorem factor₁ : Nat.Prime 3045253 :=
  lucas 5 [(2,2),(3,1),(7,2),(5179,1)] (by norm_num [CheckRound.Primes])
    (by decide +kernel)

private theorem factor₂ : Nat.Prime 19305636331 :=
  lucas 3 [(2,1),(3,1),(5,1),(139,1),(191,1),(24239,1)]
    (by norm_num [CheckRound.Primes]) (by decide +kernel)

private theorem prime₁ : Nat.Prime 26467755544441 :=
  lucas 11 [(2,3),(3,2),(5,1),(7,1),(3449,1),(3045253,1)]
    (by norm_num [CheckRound.Primes,factor₁]) (by decide +kernel)

private theorem prime₂ : Nat.Prime 583802442649441 :=
  lucas 13 [(2,5),(3,3),(5,1),(7,1),(19305636331,1)]
    (by norm_num [CheckRound.Primes,factor₂]) (by decide +kernel)

theorem four_product_first :
    Nat.Prime 26467755544441 ∧ 26467755544441%840 = 1 ∧
    FirstSteps 26467755544441 17 18 ∧ HasPairs 26467755544441 16 4 := by
  refine ⟨prime₁,by decide,?_,?_⟩
  · exact (first_steps (r := 17) (t := 18) prime₁ (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (beforeI (by decide +kernel)) (fun s hs st _ => beforeII (by decide +kernel) s hs st)).1
  · have h := many_pairs (S := {71,167,191}) (q := 71) (B := 16) prime₁ (by decide)
      (by simp) (by norm_num) (by decide +kernel) (by decide +kernel)
    simpa using h

theorem four_split_first :
    Nat.Prime 583802442649441 ∧ 583802442649441%840 = 1 ∧
    FirstSteps 583802442649441 53 48 ∧ HasPairs 583802442649441 47 4 := by
  refine ⟨prime₂,by decide,?_,?_⟩
  · exact (first_steps (r := 53) (t := 48) prime₂ (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (beforeI (by decide +kernel)) (fun s hs st _ => beforeII (by decide +kernel) s hs st)).1
  · have h := many_pairs (S := {191,239,263}) (q := 191) (B := 47) prime₂ (by decide)
      (by simp) (by norm_num) (by decide +kernel) (by decide +kernel)
    simpa using h

#print axioms product_sign
#print axioms no_product_square
#print axioms no_split_square
#print axioms excluded_split
#print axioms first_steps
#print axioms least_product
#print axioms many_divisors
#print axioms many_pairs
#print axioms prescribed
#print axioms prescribed_density
#print axioms product_first
#print axioms split_first
#print axioms four_product_first
#print axioms four_split_first

end ErdosStraus.Joint.Check
