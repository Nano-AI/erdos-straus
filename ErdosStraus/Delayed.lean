module

public import ErdosStraus.Construction
public import ErdosStraus.SplitClasses
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! How a long initial run of failed split tests can coexist with many
distinct solutions at the very same prime. This concerns the t search
only. The indices of DepthHit are different. -/
public section
namespace ErdosStraus
open scoped NumberTheorySymbols

/-- A prime in two progressions, chosen larger than N. -/
private theorem simultaneous_prime {L Q : ℕ} (hl : 0 < L) (hq : 0 < Q)
    (co : L.Coprime Q) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 1 [MOD L] ∧ Q ∣ p+1 := by
  obtain ⟨a,h1,h2⟩ := Nat.chineseRemainder co 1 (Q-1)
  have ca : a.Coprime L := by
    rw [Nat.coprime_iff_gcd_eq_one,h1.gcd_eq,Nat.gcd_one_left]
  have cb : a.Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one,h2.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    have h : (Q-1).Coprime (Q-1+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel hq] at h
  obtain ⟨p,lt,hp,r⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.ne_of_gt (Nat.mul_pos hl hq)) (ca.mul_right cb)
  refine ⟨p,hp,lt,(r.of_dvd (dvd_mul_right L Q)).trans h1,?_⟩
  have e := ((r.of_dvd (dvd_mul_left Q L)).trans h2).add_right 1
  rw [Nat.sub_add_cancel hq] at e
  exact (e.dvd_iff (dvd_refl Q)).mpr (dvd_refl Q)

/-- If q = 4t−1 divides p+1 and q < p, the symmetric split d=m=t
gives a strictly ordered triple whose middle denominator is pt. -/
theorem symmetric_split {p t q : ℕ} (eq : 4*t = q+1) (lt : q < p) (dv : q ∣ p+1) :
    SplitHit p t ∧ ∃ x z : ℕ, 0 < x ∧ x < p*t ∧ p*t < z ∧
      4*x*(p*t)*z = p*((p*t)*z+x*z+x*(p*t)) := by
  have pos : 0 < t := by omega
  constructor
  · refine ⟨t,t,(pow_two _).symm,?_⟩
    rw [show 4*t-1 = q by omega,show p+4*t = p+1+q by omega]
    exact dvd_add dv (dvd_refl _)
  obtain ⟨b,hb⟩ := dv
  have large : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have small : b < p := by
    have := Nat.mul_le_mul_right b (show 3 ≤ q by omega)
    omega
  refine ⟨b*t,p*t*b,by positivity,Nat.mul_lt_mul_of_pos_right small pos,?_,?_⟩
  · simpa only [mul_one] using
      Nat.mul_lt_mul_of_pos_left large (Nat.mul_pos (show 0 < p by omega) pos)
  have key : 4*t*b = p+1+b := by rw [eq,add_mul,← hb,one_mul]
  calc
    _ = (p*p*t*t*b)*(4*t*b) := by ring
    _ = _ := by rw [key]; ring

/-- Fix any length B and target count K. Arbitrarily large primes in
class 1 mod 840 miss the first B splits while having at least K sorted
solutions. Distinct indices select distinct middle denominators. All
numbers through B also have Jacobi symbol +1 modulo the chosen prime. -/
theorem many_after_misses (B K N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ B → J((j : ℤ) | p) = 1 ∧ ¬ SplitHit p j) ∧
      ∃ t : Fin K → ℕ, Function.Injective t ∧ ∀ i : Fin K,
        B < t i ∧ SplitHit p (t i) ∧ ∃ x z : ℕ, 0 < x ∧ x < p*t i ∧ p*t i < z ∧
          4*x*(p*t i)*z = p*((p*t i)*z+x*z+x*(p*t i)) := by
  let L := Nat.factorial (4*B+840)
  let R := 4*L-1
  let Q := R^(2*K)
  have hl : 0 < L := Nat.factorial_pos _
  have hr : 1 < R := by unfold R; omega
  have hq : 0 < Q := pow_pos (by omega : 0 < R) _
  have co : L.Coprime R := by
    have cs : R.Coprime (R+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [show R+1 = 4*L by unfold R; omega] at cs
    exact (Nat.coprime_mul_iff_right.mp cs).2.symm
  obtain ⟨p,hp,gt,one,dv⟩ := simultaneous_prime hl hq (co.pow_right _) (max N Q)
  have rem {u : ℕ} (lo : 1 < u) (hi : u ≤ 4*B+840) : p%u = 1 := by
    have h : p%u = 1%u := one.of_dvd (Nat.dvd_factorial (by omega) hi)
    exact h.trans (Nat.mod_eq_of_lt lo)
  have hc : p%840 = 1 := rem (by decide) (by omega)
  let q (i : Fin K) := R^(2*i.val+1)
  let t (i : Fin K) := (q i+1)/4
  have eq (i : Fin K) : 4*t i = q i+1 := by
    have hm : q i % 4 = 3 := by
      unfold q
      rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (R^2),
        show R^2%4 = 1 by rw [Nat.pow_mod,show R%4 = 3 by unfold R; omega],
        one_pow,show R%4 = 3 by unfold R; omega]
      decide
    unfold t; omega
  have misses (j : ℕ) (pos : 0 < j) (le : j ≤ B) :
      J((j : ℤ) | p) = 1 ∧ ¬ SplitHit p j := by
    refine ⟨?_,no_split_at_one pos (rem (by omega) (by omega))⟩
    rw [jacobiSym.mod_right' j (Nat.odd_iff.mpr (by omega)), rem (by omega) (by omega),
      jacobiSym.one_right]
  refine ⟨p,hp,by omega,hc,misses,t,?_,?_⟩
  · have inc : StrictMono t := by
      intro i j hij
      have h : q i < q j := Nat.pow_lt_pow_right hr (by change i.val < j.val at hij; omega)
      have := eq i
      have := eq j
      omega
    exact inc.injective
  · intro i
    have d : q i ∣ Q := pow_dvd_pow R (by have := i.isLt; omega)
    have lt : q i < p := (Nat.le_of_dvd hq d).trans_lt (by omega)
    have sol := symmetric_split (eq i) lt (dvd_trans d dv)
    refine ⟨?_,sol⟩
    by_contra! le
    exact (misses _ (by have := eq i; omega) le).2 sol.1

end ErdosStraus
