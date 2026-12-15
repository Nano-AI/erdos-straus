module

public import ErdosStraus.CoordinateSign
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-!
If the prime factors of N are one modulo four with large least nonresidue,
only the two lowest coefficients of a proposed formula matter at squares.
The multiplier of N² is completely unrestricted.
-/
public section
namespace ErdosStraus.Coordinate
open scoped NumberTheorySymbols
variable {N T Q q H w E r : ℕ} {C D K : ℤ}

theorem Occurs.scaled_residual (o : Occurs N (N*T)) (hs : 4*T = 1+Q) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ Q*y*z = N*T*(y+z) := by
  obtain ⟨pos,y,z,hy,hz,eq⟩ := o
  have hn := Nat.pos_of_mul_pos_right pos
  have shift : 4*(N*T) = N+N*Q := by
    rw [← mul_assoc, mul_comm 4 N, mul_assoc, hs, mul_add, mul_one]
  refine ⟨y,z,hy,hz,Nat.eq_of_mul_eq_mul_left hn ?_⟩
  rw [← mul_assoc N,← mul_assoc N,slice_equation shift eq,mul_assoc]

/-- No N-multiple works when 4T-1 has positive sign at all primes of N. -/
theorem Occurs.scaled_forbidden (o : Occurs N (N*T)) (hs : 4*T = 1+Q)
    (loc : ∀ r : ℕ, r.Prime → r ∣ N → r%4 = 1 ∧ J((Q : ℤ) | r) = 1) : False := by
  have ht := Nat.pos_of_mul_pos_left o.1
  have hn := Nat.pos_of_mul_pos_right o.1
  obtain ⟨y,z,hy,hz,bal⟩ := o.scaled_residual hs
  have signs (r : ℕ) (hr : r.Prime) (d : r ∣ N) : J((r : ℤ) | Q) = 1 := by
    obtain ⟨one,pos⟩ := loc r hr d
    rwa [jacobiSym.quadratic_reciprocity_one_mod_four one (Nat.odd_iff.mpr (by omega))]
  have jt : J((T : ℤ) | Q) = 1 := by
    rw [transfer (by decide) hs ht (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)),
        jacobiSym.one_right]
  obtain ⟨r,hr,d,neg⟩ := negative_in_second (by omega) hn ht hy hz bal signs jt
  rw [transfer_prime (by decide) hs hr d,jacobiSym.one_right] at neg
  contradiction

/-- In the opposite extreme N divides 4T−1. The Jacobi obstruction now
comes entirely from T, even if N is composite. -/
theorem Occurs.scaled_full (o : Occurs N (N*T)) (hm : N%4 = 1)
    (hs : 4*T = 1+N*q) : TwoNegative N T := by
  have ht := Nat.pos_of_mul_pos_left o.1
  have hn := Nat.pos_of_mul_pos_right o.1
  have mq : q%4 = 3 := by
    have v : N*q%4 = 3 := by omega
    rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod] at v
    exact v
  obtain ⟨y,z,hy,hz,bal⟩ := o.scaled_residual hs
  have res : q*y*z = T*(y+z) := Nat.eq_of_mul_eq_mul_left hn (by
    rw [← mul_assoc N,← mul_assoc N,bal,mul_assoc])
  have jt : J((T : ℤ) | N) = 1 := by
    have h := sign_add (b := 1) (dvd_mul_right N q)
    rw [add_comm,← hs,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,
        jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),one_mul,Nat.cast_one,
        jacobiSym.one_left] at h
    exact h
  have u := transfer (by decide) hs ht (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0))
  rw [jacobiSym.mul_right' _ hn.ne' (by omega : q ≠ 0),jt,one_mul,jacobiSym.one_right] at u
  obtain ⟨r,hr,d,neg⟩ := negative_of_split mq ht hy hz res u
  have f := transfer_prime (by decide) hs hr d
  rw [jacobiSym.mul_right' _ hn.ne' (by omega : q ≠ 0),neg,mul_neg_one,jacobiSym.one_right] at f
  exact two_of_positive ht jt hr d (by omega)

/-- All primes of N are one modulo four with least nonresidue above 5H. -/
structure Good (N H : ℕ) : Prop where
  pos : 0 < N
  local_sign : ∀ r : ℕ, r.Prime → r ∣ N → r%4 = 1 ∧
    ∀ a : ℕ, 0 < a → a ≤ 5*H → J((a : ℤ) | r) = 1

theorem Good.mod_four (g : Good N H) : N%4 = 1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases one : N = 1
    · rw [one]
    obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd one
    have jr := (g.local_sign r hr d).1
    obtain ⟨v,rfl⟩ := d
    have hv := Nat.pos_of_mul_pos_left g.pos
    have lt : v < r*v := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hv
    have gv : Good v H := ⟨hv,fun t ht dt => g.local_sign t ht
      (dvd_trans dt (Nat.dvd_mul_left _ _))⟩
    rw [Nat.mul_mod,jr,ih v lt gv]

theorem Good.small (g : Good N H) (hd : D ≠ 0) (bd : D.natAbs ≤ 5*H)
    (hr : r.Prime) (dr : r ∣ N) : J(D | r) = 1 := by
  obtain ⟨one,loc⟩ := g.local_sign r hr dr
  have j := loc _ (Int.natAbs_pos.mpr hd) bd
  by_cases d : 0 ≤ D
  · rwa [show (D.natAbs : ℤ) = D by omega] at j
  rw [show (D.natAbs : ℤ) = -D by omega,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four one,one_mul] at j
  exact j

theorem Good.coprime (g : Good N H) (he : 0 < E) (be : E ≤ H) : N.Coprime E := by
  apply Nat.coprime_of_dvd
  intro r hr dr de
  have j := (g.local_sign r hr dr).2 r hr.pos (by have := Nat.le_of_dvd he de; omega)
  have h : J((r : ℤ) | r) = J(0 | r) := by
    rw [jacobiSym.mod_left (r : ℤ) r,Int.emod_self]
  rw [h,jacobiSym.zero_left hr.one_lt] at j
  contradiction

theorem Good.large (g : Good N H) (hr : r.Prime) (neg : J((r : ℤ) | N) = -1) :
    5*H < r := by
  by_contra! small
  have j := positive_right (a := r) g.pos fun p hp d => (g.local_sign p hp d).2 r hr.pos small
  omega

theorem Good.residue (g : Good N H) (he : 0 < E) (be : E ≤ H)
    (hd : D ≠ 0) (bd : D.natAbs ≤ 5*H) (fit : (E : ℤ)*w = D+K*N)
    (hr : r.Prime) (dr : r ∣ N) : r%4 = 1 ∧ J((w : ℤ) | r) = 1 := by
  obtain ⟨one,loc⟩ := g.local_sign r hr dr
  have h : J((E : ℤ)*w | r) = J(D | r) := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [fit,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (by exact_mod_cast dr) K
  rw [jacobiSym.mul_left,loc _ he (by omega),one_mul,g.small hd bd hr dr] at h
  exact ⟨one,h⟩

/-- The common denominator, linear term and constant term are small.
K can absorb the value of an arbitrary higher-degree integral polynomial. -/
@[expose] def LowTerms (N H w : ℕ) : Prop :=
  ∃ (E : ℕ) (C D K : ℤ), 0 < E ∧ E ≤ H ∧ C.natAbs ≤ H ∧ D.natAbs ≤ H ∧
    (E : ℤ)*w = D + C*N + K*N^2

theorem low_terms (g : Good N H) (o : Occurs N w)
    (he : 0 < E) (be : E ≤ H) (bc : C.natAbs ≤ H) (bd : D.natAbs ≤ H)
    (fit : (E : ℤ)*w = D + C*N + K*N^2) :
    (D ≠ 0 ∧ w.Coprime N ∧ TwoNegative N w) ∨
    (D = 0 ∧ 4*C = E ∧ ∃ T : ℕ, w = N*T ∧ TwoNegative N T) := by
  by_cases hd : D = 0
  · right
    have e := g.coprime he be
    have div : (N : ℤ) ∣ E*(w : ℤ) := by
      refine ⟨C+K*N,?_⟩
      rw [fit,hd]; ring
    have dv : N ∣ E*w := by exact_mod_cast div
    obtain ⟨T,rfl⟩ := e.dvd_of_dvd_mul_left dv
    have t := Nat.pos_of_mul_pos_left o.1
    have h : (E : ℤ)*T = C+K*N := by
      apply mul_left_cancel₀ (show (N : ℤ) ≠ 0 from by exact_mod_cast g.pos.ne')
      push_cast at fit
      rw [hd] at fit
      linear_combination fit
    obtain ⟨Q,hs⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ 4*T)
    have eq : (E : ℤ)*Q = (4*C-E)+4*K*N := by
      have hs' : 4*(T : ℤ) = 1+Q := by exact_mod_cast hs
      linear_combination 4*h - (E : ℤ)*hs'
    have zero : 4*C-E = 0 := by
      by_contra ne
      exact o.scaled_forbidden hs fun _ hr d => g.residue he be ne (by omega) eq hr d
    have div' : (N : ℤ) ∣ E*(Q : ℤ) := by
      refine ⟨4*K,?_⟩
      rw [eq,zero]; ring
    have dv' : N ∣ E*Q := by exact_mod_cast div'
    obtain ⟨q,rfl⟩ := e.dvd_of_dvd_mul_left dv'
    exact ⟨hd,sub_eq_zero.mp zero,T,rfl,o.scaled_full g.mod_four hs⟩
  · left
    have eq : (E : ℤ)*w = D+(C+K*N)*N := by rw [fit]; ring
    have loc := fun (r : ℕ) (hr : r.Prime) (d : r ∣ N) =>
      g.residue he be hd (by omega) eq hr d
    have j := positive_right (a := w) g.pos fun r hr d => (loc r hr d).2
    have gc : Int.gcd (w : ℤ) N = 1 := by
      by_contra bad
      have z := jacobiSym.eq_zero_iff.mpr ⟨g.pos.ne',bad⟩
      omega
    rw [Int.gcd_natCast_natCast] at gc
    exact ⟨hd,gc,o.locally_positive g.mod_four loc⟩

/-- At such squares there is no matching entry in any representation.
No size or coprimality conditions are placed on the other entries. -/
theorem square_exclusion {m : ℕ} (g : Good (m^2) H) (o : Occurs (m^2) w) :
    ¬ LowTerms (m^2) H w := by
  rintro ⟨E,C,D,K,he,be,bc,bd,fit⟩
  rcases low_terms g o he be bc bd fit with ⟨_,_,neg⟩ | ⟨_,_,_,_,neg⟩ <;>
    exact neg.not_square rfl

end ErdosStraus.Coordinate
