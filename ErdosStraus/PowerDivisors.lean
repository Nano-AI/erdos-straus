module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ModEq

/-!
Cyclotomic factors at a set of indices for which primes dividing the index
cannot divide the value. One prime divisor at each index suffices, and
the multiplicative order makes all those primes different.
-/
public section
namespace ErdosStraus.Powers
open Polynomial
variable {e q X M : ℕ}

/-- For each prime of 2e some divisor of 2e coprime to it is at least
as large. This avoids any primitive divisor theorem. -/
@[expose] def Index (e : ℕ) : Prop :=
  1 < e ∧ ∀ q : ℕ, q.Prime → q ∣ 2*e →
    ∃ k : ℕ, k ∣ 2*e ∧ ¬q ∣ k ∧ q ≤ k

private theorem root_of_factor {n : ℕ}
    (d : q ∣ (eval (X : ℤ) (cyclotomic n ℤ)).natAbs) :
    IsRoot (cyclotomic n (ZMod q)) (X : ZMod q) := by
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd] at d
  change Int.castRingHom (ZMod q) (eval (X : ℤ) (cyclotomic n ℤ)) = 0 at d
  rwa [← eval₂_at_apply,eval₂_eq_eval_map,map_cyclotomic,map_natCast,← IsRoot.def] at d

/-- In characteristic q the root order is the q-free part of the index.
Here that part cannot be at most q−1 unless q misses the index entirely. -/
theorem Index.primitive (i : Index e) (hq : q.Prime)
    (root : IsRoot (cyclotomic (2*e) (ZMod q)) (X : ZMod q)) :
    IsPrimitiveRoot (X : ZMod q) (2*e) ∧ 2*e ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have nz : (X : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hq.coprime_iff_not_dvd.mp (coprime_of_root_cyclotomic root).symm
  have eq := ZMod.pow_card_sub_one_eq_one nz
  have nd : ¬ q ∣ 2*e := by
    intro dv
    obtain ⟨k,dk,nk,lo⟩ := i.2 q hq dv
    obtain ⟨a,m,nm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show 2*e ≠ 0 by have := i.1; omega) q hq.ne_one
    have : NeZero (m : ZMod q) := ⟨by rwa [Ne,ZMod.natCast_eq_zero_iff]⟩
    rw [h] at root dk
    have pm := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root
    have ku := (hq.coprime_iff_not_dvd.mpr nk).symm.pow_right a
    have dkm := ku.dvd_of_dvd_mul_left dk
    have b := hq.two_le
    have := Nat.le_of_dvd (by omega : 0 < q-1)
      (dvd_trans dkm (pm.dvd_of_pow_eq_one _ eq))
    omega
  have : NeZero ((↑(2*e : ℕ)) : ZMod q) := ⟨by rwa [Ne,ZMod.natCast_eq_zero_iff]⟩
  have h := isRoot_cyclotomic_iff.mp root
  exact ⟨h,h.dvd_of_pow_eq_one _ eq⟩

/-- The prime selected for e distinguishes e by the order of X modulo q. -/
theorem Index.factor (i : Index e) (hx : 1 < X) :
    ∃ q : ℕ, q.Prime ∧ orderOf (X : ZMod q) = 2*e ∧ 2*e < q ∧ q ∣ X^e+1 := by
  have lo := sub_one_lt_natAbs_cyclotomic_eval (n := 2*e)
    (by have := i.1; omega) (ne_of_gt hx)
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (by omega :
    (eval (X : ℤ) (cyclotomic (2*e) ℤ)).natAbs ≠ 1)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨prim,div⟩ := i.primitive hq (root_of_factor d)
  have le := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) div
  refine ⟨q,hq,prim.eq_orderOf.symm,by have := hq.two_le; omega,?_⟩
  have h : ((X : ZMod q)^e)^2 = 1 := by rw [← pow_mul,mul_comm]; exact prim.pow_eq_one
  have neg : (X : ZMod q)^e = -1 := (sq_eq_one_iff.mp h).resolve_left fun good => by
    have pos := i.1
    have := Nat.le_of_dvd (by omega : 0 < e) (prim.dvd_of_pow_eq_one _ good)
    omega
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,neg,neg_add_cancel]

theorem add_one_dvd {a b : ℕ} (odd : Odd b) : a+1 ∣ a^b+1 := by
  have h := odd.add_dvd_pow_add_pow (a : ℤ) 1
  rw [one_pow] at h
  exact_mod_cast h

theorem divisor_of_odd {a b : ℕ} (odd : Odd b) (d : a ∣ b) :
    X^a+1 ∣ X^b+1 := by
  obtain ⟨v,rfl⟩ := d
  rw [pow_mul]
  exact add_one_dvd (Nat.odd_mul.mp odd).2

/-- Each selected factor is new, even compared with the entire X+1. -/
theorem fresh {s : ℕ} (hq : q.Prime) (he : 1 < e)
    (o : orderOf (X : ZMod q) = 2*e) (hs : s ∣ X+1) : q.Coprime s := by
  apply hq.coprime_iff_not_dvd.mpr
  intro d
  have z := (ZMod.natCast_eq_zero_iff (X+1) q).mpr (dvd_trans d hs)
  rw [Nat.cast_add,Nat.cast_one] at z
  have g : (X : ZMod q)^2 = 1 := by
    rw [eq_neg_of_add_eq_zero_left z,neg_sq,one_pow]
  have f := orderOf_dvd_of_pow_eq_one g
  rw [o] at f
  have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) f
  omega

end ErdosStraus.Powers
