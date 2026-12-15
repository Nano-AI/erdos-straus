module

public import ErdosStraus.NoSwap
public import ErdosStraus.ExactDensity
import Mathlib.Algebra.GCDMonoid.Nat

/-! Exact prime density of the product test at a fixed product d. Each
divisor q ≡ 3 (mod 4) of 4d+1 contributes a different reduced residue. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

/-- The least positive s for which d divides s². -/
@[expose] def squareStep (d : ℕ) (hd : 0 < d) : ℕ :=
  Nat.find (show ∃ s : ℕ, 0 < s ∧ d ∣ s^2 from ⟨d,hd,by rw [sq]; exact dvd_mul_right _ _⟩)

theorem squareStep_spec {d : ℕ} (hd : 0 < d) :
    0 < squareStep d hd ∧ d ∣ (squareStep d hd)^2 := by
  unfold squareStep
  exact Nat.find_spec (show ∃ s : ℕ, 0 < s ∧ d ∣ s^2 from ⟨d,hd,by rw [sq]; simp⟩)

/-- The integers with square divisible by d are exactly the multiples of s. -/
theorem squareStep_iff {d : ℕ} (hd : 0 < d) (x : ℕ) : d ∣ x^2 ↔ squareStep d hd ∣ x := by
  let s := squareStep d hd
  obtain ⟨hs,ds⟩ := squareStep_spec hd
  constructor
  · intro dx
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra nz
    have cross : d ∣ x*s := by
      apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      rw [mul_pow,pow_two d]
      exact Nat.mul_dvd_mul dx ds
    have rem : d ∣ (x%s)^2 := by
      have eq : (x%s)^2 + (x*s)*(2*(x/s)) = x^2 + s^2*(x/s)^2 := by
        generalize he : x%s = r
        generalize hk : x/s = k
        have e := Nat.mod_add_div x s
        rw [he,hk] at e
        rw [← e]; ring
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd cross (2*(x/s)))).mpr
      rw [eq]
      exact dvd_add dx (Nat.dvd_mul_right_of_dvd ds _)
    exact (Nat.not_le_of_lt (Nat.mod_lt x hs))
      (Nat.find_min' (show ∃ s : ℕ, 0 < s ∧ d ∣ s^2 from ⟨d,hd,by rw [sq]; simp⟩)
        ⟨Nat.pos_of_ne_zero nz,rem⟩)
  · intro e
    exact dvd_trans ds (pow_dvd_pow_of_dvd e _)

@[expose] def productShifts (d : ℕ) : Finset ℕ :=
  (4*d+1).divisors.filter (fun q => q%4 = 3)

/-- The small-shift product test with the product uv fixed to d. -/
@[expose] def AtProduct (d p : ℕ) : Prop :=
  p%4 = 1 ∧ ∃ q x : ℕ, 2 < q ∧ q < p ∧ 4*x = p+q ∧ d ∣ x^2 ∧ q ∣ 4*d+1

theorem atProduct_slice {d p : ℕ} (hp : p.Prime) (hit : AtProduct d p) :
    ∃ x, Slice p x := by
  obtain ⟨_,q,x,hq,lt,eq,dx,dq⟩ := hit
  rw [sq] at dx
  obtain ⟨u,v,du,dv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dx
  exact ⟨x,(slice_iff_two_tests hp hq lt eq).mpr ⟨_,_,du,dv,.inr (by
    rw [add_comm,mul_assoc]; exact dq)⟩⟩

private theorem shift_spec {d q : ℕ} :
    q ∈ productShifts d ↔ q ∣ 4*d+1 ∧ q%4 = 3 := by
  simp [productShifts,Nat.mem_divisors]

private theorem neg_shift {W : ℕ} (hw : 0 < W) (q : ℕ) :
    W - q%W + q ≡ 0 [MOD W] := by
  have eq := (Nat.mod_modEq q W).symm.add_left (W-q%W)
  rw [Nat.sub_add_cancel (Nat.mod_lt q hw).le] at eq
  exact eq.trans Nat.modulus_modEq_zero

private theorem reduced {d W q : ℕ} (hw : 0 < W) (large : 1 < W) (dv : W ∣ 4*d)
    (hq : q ∈ productShifts d) : W - q%W < W ∧ (W - q%W).Coprime W := by
  have cop : (W - q%W).Coprime W := by
    refine Nat.coprime_of_dvd fun r hr dr dw => ?_
    have dq := (Nat.dvd_add_iff_right dr).mpr (dvd_trans dw (Nat.modEq_zero_iff_dvd.mp (neg_shift hw q)))
    have one := (Nat.dvd_add_iff_right (dvd_trans dw dv)).mpr
      (dvd_trans dq (shift_spec.mp hq).1)
    exact hr.ne_one (Nat.eq_one_of_dvd_one one)
  refine ⟨?_,cop⟩
  by_contra! ge
  rw [show W - q%W = W by omega,Nat.coprime_self] at cop
  omega

private theorem shift_class_iff {d p : ℕ} (hd : 0 < d) (large : 4*d+1 < p) :
    let W := 4*squareStep d hd
    p%W ∈ (productShifts d).image (fun q => W - q%W) ↔ AtProduct d p := by
  intro W
  have hs := (squareStep_spec hd).1
  have hw : 0 < W := by unfold W; omega
  have dv : W ∣ 4*d := Nat.mul_dvd_mul_left _ ((squareStep_iff hd d).mp (by rw [sq]; simp))
  rw [mem_image]
  constructor
  · rintro ⟨q,hq,eq⟩
    obtain ⟨dq,three⟩ := shift_spec.mp hq
    have add : W ∣ p+q := by
      have h := neg_shift hw q
      rw [eq] at h
      exact Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq p W).symm.add_right q).trans h)
    obtain ⟨t,ht⟩ := add
    unfold W at ht
    rw [mul_assoc] at ht
    exact ⟨by omega,q,_,by omega,(Nat.le_of_dvd (by omega) dq).trans_lt large,ht.symm,
      (squareStep_iff hd _).mpr (dvd_mul_right _ _),dq⟩
  · rintro ⟨one,q,x,_,_,eq,dx,dq⟩
    have hq := shift_spec.mpr (show q ∣ 4*d+1 ∧ q%4=3 from ⟨dq,by omega⟩)
    have add : W ∣ p+q := eq ▸ Nat.mul_dvd_mul_left 4 ((squareStep_iff hd x).mp dx)
    have eq' := Nat.ModEq.add_right_cancel' q ((neg_shift hw q).trans add.modEq_zero_nat.symm)
    have bound := (reduced hw (by unfold W; omega) dv hq).1
    exact ⟨q,hq,(Nat.mod_eq_of_lt bound).symm.trans eq'⟩

/-- Exact limiting proportion among all primes. The number of contributing
classes equals the number of shifts, with no inclusion-exclusion correction. -/
theorem product_prime_density {d : ℕ} (hd : 0 < d) :
    Tendsto (fun H => proportion (Nat.primesLE H) (AtProduct d)) atTop
      (𝓝 (((productShifts d).card : ℝ) / (4*squareStep d hd).totient)) := by
  let W := 4*squareStep d hd
  have ⟨hs,ds⟩ := squareStep_spec hd
  have hw : 0 < W := by unfold W; omega
  have dv : W ∣ 4*d := Nat.mul_dvd_mul_left _ ((squareStep_iff hd d).mp (by rw [sq]; simp))
  let U := (productShifts d).image (fun q => W-q%W)
  have card : U.card = (productShifts d).card := by
    apply card_image_of_injOn
    intro q hq v hv same
    change W-q%W = W-v%W at same
    obtain ⟨dq,three⟩ := shift_spec.mp hq
    have qlt := Nat.mod_lt q hw
    have vlt := Nat.mod_lt v hw
    have eq : q%W = v%W := by omega
    exact shift_residue_inj (by decide : 1 < 4) ds dq (shift_spec.mp hv).1 (by omega) eq
  have good : ∀ a ∈ U, a < W ∧ a.Coprime W := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact reduced hw (by unfold W; omega) dv hq
  have lim := prime_classes_limit hw U good
  rw [card] at lim
  exact prime_limit_transfer lim (proportion_initial prime_sample_grows (4*d+1))
    (fun _ _ gt => shift_class_iff hd (not_le.mp gt))

/-- The same count conditional on p ≡ 1 modulo 4. -/
theorem product_conditional_density {d : ℕ} (hd : 0 < d) :
    Tendsto (fun H => proportion (primesInClassLE 1 4 H) (AtProduct d)) atTop
      (𝓝 (2*((productShifts d).card : ℝ) / (4*squareStep d hd).totient)) := by
  classical
  have base := prime_class_proportion (show Nat.Coprime 1 4 by decide)
  rw [show Nat.totient 4 = 2 by decide +kernel,Nat.cast_ofNat] at base
  have ratio := (product_prime_density hd).div base (by norm_num)
  rw [div_inv_eq_mul,div_mul_eq_mul_div,mul_comm _ (2 : ℝ)] at ratio
  apply ratio.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with H h
  have h' : (Nat.primeCounting H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
  have eq : (Nat.primesLE H).filter (AtProduct d) =
      (primesInClassLE 1 4 H).filter (AtProduct d) := by
    ext p
    simp only [primesInClassLE,Nat.primesLE_eq_filter_Ioc_zero,mem_filter]
    exact ⟨fun ⟨⟨iv,hp⟩,hit⟩ => ⟨⟨iv,hp,hit.1⟩,hit⟩,fun ⟨⟨iv,hp,_⟩,hit⟩ => ⟨⟨iv,hp⟩,hit⟩⟩
  simp only [proportion_def,eq,Nat.primesLE_card_eq_primeCounting,Pi.div_apply]
  exact div_div_div_cancel_right₀ h' _ _

end ErdosStraus
