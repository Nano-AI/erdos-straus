module

public import ErdosStraus.PairFilter
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.PrimesCongruentOne

/-! A common necessary condition for the four searches. Each successful
test uses a prime quadratic nonresidue modulo p. No fixed finite supply
of primes suffices to witness success for every p. -/
public section
namespace ErdosStraus
open scoped NumberTheorySymbols

private theorem neg_of_sum {a u v : ℕ} (ha : a%4 = 3) (h : a ∣ u+v) :
    J((u : ℤ) | a) = -J((v : ℤ) | a) := by
  have eq : J((u : ℤ) | a) = J(-(v : ℤ) | a) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(v : ℤ) - u = -↑(u+v) by push_cast; ring, dvd_neg]
    exact_mod_cast h
  have oa : Odd a := Nat.odd_iff.mpr (by omega)
  rw [eq,jacobiSym.neg _ oa,ZMod.χ₄_nat_three_mod_four ha,neg_one_mul]

/-- In the first denominator test the selected product uv has sign −1. -/
theorem x_test_nonresidue {p a x u v : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hi : a < p) (hs : 4*x = p+a) (hu : u ∣ x) (hv : v ∣ x)
    (h : a ∣ u+v ∨ a ∣ 1+4*u*v) : J(((u*v : ℕ) : ℤ) | p) = -1 := by
  have ha : a%4 = 3 := by omega
  have hx : 0 < x := by omega
  have pos := Nat.mul_pos (Nat.pos_of_dvd_of_pos hu hx) (Nat.pos_of_dvd_of_pos hv hx)
  have div : u*v ∣ x^2 := by rw [pow_two]; exact Nat.mul_dvd_mul hu hv
  rw [← transfer hm hs pos div]
  rcases h with sum | prod
  · have cx := (Nat.coprime_mul_iff_right.mp (shift_coprime hp (by omega) hi hs)).2
    have cop := Nat.Coprime.coprime_dvd_right hv cx
    have gc : Int.gcd (v : ℤ) a = 1 := by
      rw [Int.gcd_natCast_natCast]; exact cop.symm.gcd_eq_one
    rw [Nat.cast_mul,jacobiSym.mul_left,neg_of_sum ha sum,neg_mul,← pow_two,
        jacobiSym.sq_one gc]
  · have eq := neg_of_sum ha prod
    rw [mul_assoc,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),one_mul,
        jacobiSym.one_left] at eq
    omega

/-- Each multiplier factor 4Y−1 with j dividing Y² has sign −1. -/
theorem multiplier_factor_nonresidue {p j Y : ℕ} (hm : p%4 = 1) (hj : 0 < j)
    (hy : 0 < Y) (h : 4*Y-1 ∣ 4*p*j+1) (hd : j ∣ Y^2) :
    J(((4*Y-1 : ℕ) : ℤ) | p) = -1 := by
  have ha : (4*Y-1)%4 = 3 := by omega
  have oa : Odd (4*Y-1) := Nat.odd_iff.mpr (by omega)
  have eq := neg_of_sum ha h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four oa,
    transfer (p := 1) (by decide) (by omega : 4*Y = 1+(4*Y-1)) hj hd,
    jacobiSym.one_right,jacobiSym.one_left,one_mul,mul_one] at eq
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' oa hm]
  exact eq

/-- The divisor d of Z² chosen by the last-denominator test has sign −1. -/
theorem last_test_nonresidue {p v Z d : ℕ} (hm : p%4 = 1)
    (hs : 4*Z = p*v+1) (hd : 0 < d) (dv : d ∣ Z^2) (sum : v ∣ Z+d) :
    J((d : ℤ) | p) = -1 := by
  have hv : v%4 = 3 := by
    have h : (p*v)%4 = 3 := by omega
    rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod] at h
    exact h
  have ov : Odd v := Nat.odd_iff.mpr (by omega)
  have unit : J((Z : ℤ) | v) = 1 := by
    have h : J(((4*Z : ℕ) : ℤ) | v) = J((1 : ℤ) | v) := by
      rw [hs]
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      push_cast
      rw [show 1 - ((p : ℤ)*v+1) = -(↑p * ↑v) by ring,dvd_neg]
      exact dvd_mul_left _ _
    rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.at_four ov,
        jacobiSym.one_left,one_mul] at h
    exact h
  have neg := neg_of_sum hv sum
  rw [unit] at neg
  have eq := transfer (p := 1) (by decide) (by omega : 4*Z = 1+p*v) hd dv
  rw [jacobiSym.mul_right' _ (by omega : p ≠ 0) (by omega : v ≠ 0),
      jacobiSym.one_right,show J((d : ℤ) | v) = -1 by omega,mul_neg_one] at eq
  omega

theorem nonresidue_prime_factor {p n : ℕ} (hn : 0 < n) (h : J((n : ℤ) | p) = -1) :
    ∃ q : ℕ, q.Prime ∧ J((q : ℤ) | p) = -1 ∧ q ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n = 1
    · simp [e] at h
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨r,rfl⟩ := dq
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have lt : r < q*r := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hr
    rw [Nat.cast_mul,jacobiSym.mul_left] at h
    rcases jacobiSym.trichotomy q p with h0 | h1 | neg
    · simp [h0] at h
    · rw [h1,one_mul] at h
      obtain ⟨s,hs,ns,ds⟩ := ih r lt hr h
      exact ⟨s,hs,ns,Nat.dvd_mul_left_of_dvd ds q⟩
    · exact ⟨q,hq,neg,dvd_mul_right _ _⟩

/-- Every successful round in the shift range requires a prime quadratic
nonresidue dividing one of x, 4pj+1, Z or j, according to the route. -/
theorem depth_hit_nonresidue {p j : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hj : 0 < j) (hi : 4*j-1 < p) (hit : DepthHit p j) :
    ∃ q : ℕ, q.Prime ∧ J((q : ℤ) | p) = -1 ∧
      (q ∣ p/4+j ∨ q ∣ 4*p*j+1 ∨ q ∣ (p*(4*j-1)+1)/4 ∨ q ∣ j) := by
  rcases hit with hx | hm' | ⟨Z,d,hs,pos,_,dv,sum⟩ | pair
  · obtain ⟨u,v,hu,hv,h⟩ := (slice_iff_two_tests hp (by omega) hi (by omega)).mp hx
    have xp : 0 < p/4+j := by omega
    have pos := Nat.mul_pos (Nat.pos_of_dvd_of_pos hu xp) (Nat.pos_of_dvd_of_pos hv xp)
    obtain ⟨q,hq,neg,dq⟩ := nonresidue_prime_factor pos
      (x_test_nonresidue hp hm hi (by omega) hu hv h)
    exact ⟨q,hq,neg,Or.inl ((hq.dvd_mul.mp dq).elim
      (fun h => dvd_trans h hu) (fun h => dvd_trans h hv))⟩
  · obtain ⟨Y,W,hy,_,hf,dv⟩ := (multiplier_iff_factors hj).mp hm'
    have df : 4*Y-1 ∣ 4*p*j+1 := ⟨4*W-1,hf.symm⟩
    obtain ⟨q,hq,neg,dq⟩ := nonresidue_prime_factor (by omega)
      (multiplier_factor_nonresidue hm hj hy df dv)
    exact ⟨q,hq,neg,Or.inr (Or.inl (dvd_trans dq df))⟩
  · obtain ⟨q,hq,neg,dq⟩ := nonresidue_prime_factor pos
      (last_test_nonresidue hm hs pos dv sum)
    refine ⟨q,hq,neg,Or.inr (Or.inr (Or.inl ?_))⟩
    rw [show (p*(4*j-1)+1)/4 = Z by omega]
    exact hq.dvd_of_dvd_pow (dvd_trans dq dv)
  · obtain ⟨q,hq,neg,dq⟩ := nonresidue_prime_factor hj
      (pair_nonresidue hp hm hj (by omega) pair)
    exact ⟨q,hq,neg,Or.inr (Or.inr (Or.inr dq))⟩

/-- The prime nonresidue needed by any route can be forced to exceed
an arbitrary fixed bound B. The exact rounds may still succeed. -/
theorem unbounded_witness_primes (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧
      ∀ j : ℕ, 0 < j → 4*j-1 < p → DepthHit p j →
        ∃ q : ℕ, q.Prime ∧ B < q ∧ J((q : ℤ) | p) = -1 ∧
          (q ∣ p/4+j ∨ q ∣ 4*p*j+1 ∨ q ∣ (p*(4*j-1)+1)/4 ∨ q ∣ j) := by
  have pos := Nat.factorial_pos B
  obtain ⟨p,hp,large,cong⟩ := Nat.exists_prime_gt_modEq_one
    (k := 840 * Nat.factorial B) N (by omega)
  have rem : p%840 = 1 := Eq.trans (cong.of_dvd (dvd_mul_right 840 (Nat.factorial B)))
    (by decide : 1 % 840 = 1)
  refine ⟨p,hp,large,rem,?_⟩
  intro j hj hi hit
  obtain ⟨q,hq,neg,dq⟩ := depth_hit_nonresidue hp (by omega) hj hi hit
  refine ⟨q,hq,?_,neg,dq⟩
  by_contra! small
  have d := Nat.mul_dvd_mul (by decide : 4 ∣ 840) (Nat.dvd_factorial hq.pos small)
  have he : p % (4*q) = 1 := Eq.trans (cong.of_dvd d) (Nat.mod_eq_of_lt (by have := hq.pos; omega))
  rw [jacobiSym.mod_right' q (Nat.odd_iff.mpr (by omega : p % 2 = 1)),he,
      jacobiSym.one_right] at neg
  omega

end ErdosStraus
