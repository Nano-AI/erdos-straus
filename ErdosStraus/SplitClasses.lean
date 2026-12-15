module

public import ErdosStraus.PairFilter
public import ErdosStraus.Construction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq

/-! For fixed t, compare the divisor test to the classical Type II
classes, e.g. Lemma 2.1 of Trybushnyi (arXiv:2611.14167v2) with K = 4.
A residue can correspond to more than one divisor, but at most two. -/
public section
namespace ErdosStraus
open scoped NumberTheorySymbols

/-- Reduce t/m to A/C. Then m divides t² precisely when the cancelled
factor is a multiple of C. -/
theorem split_parameters {t d m : ℕ} (ht : 0 < t) (prod : d*m = t^2) :
    ∃ A C D : ℕ, 0 < A ∧ 0 < C ∧ 0 < D ∧ A.Coprime C ∧
      t = A*C*D ∧ d = A^2*D ∧ m = C^2*D := by
  obtain ⟨A,C,cop,et,em⟩ := Nat.exists_coprime t m
  let g := t.gcd m
  change t = A*g at et
  change m = C*g at em
  have ha : 0 < A := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at et; omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m ht
  have hm : 0 < m := (Nat.pos_of_mul_pos_left (show 0 < d*m by rw [prod]; positivity))
  have hc : 0 < C := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at em; omega)
  have cancel : C*d = A^2*g := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = d*m := by rw [em]; ring
      _ = _ := by rw [prod,et]; ring
  obtain ⟨D,ed⟩ := (cop.symm.pow_right 2).dvd_of_dvd_mul_left
    (show C ∣ A^2*g from ⟨d,cancel.symm⟩)
  have hd : 0 < D := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ed; omega)
  refine ⟨A,C,D,ha,hc,hd,cop,?_,?_,?_⟩
  · rw [et,ed,mul_assoc]
  · apply Nat.eq_of_mul_eq_mul_left hc
    rw [cancel,ed]; ring
  · rw [em,ed,pow_two,mul_assoc]

private theorem relation {p t A C D : ℕ} (ht : 0 < t) (e : t = A*C*D) :
    (4*t-1) ∣ p + 4*(A^2*D) ↔ (4*t-1) ∣ p*C+A := by
  let q := 4*t-1
  have eq : q+1 = 4*(A*C*D) := by rw [← e]; unfold q; omega
  constructor
  · intro h
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right q A)).mpr
    rw [show p*C+A+q*A = (p+4*(A^2*D))*C by
      calc
        _ = p*C+(q+1)*A := by ring
        _ = _ := by rw [eq]; ring]
    exact Nat.dvd_mul_right_of_dvd h C
  · intro h
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right q p)).mpr
    rw [show p+4*(A^2*D)+q*p = (p*C+A)*(4*A*D) by
      calc
        _ = (q+1)*p+4*(A^2*D) := by ring
        _ = _ := by rw [eq]; ring]
    exact Nat.dvd_mul_right_of_dvd h _

/-- The two searches yield exactly the same set of p for each t. -/
theorem divisor_iff_typeII_class {p t : ℕ} (ht : 0 < t) :
    SplitHit p t ↔
    ∃ A C D : ℕ, 0 < A ∧ 0 < C ∧ 0 < D ∧ A.Coprime C ∧
      t = A*C*D ∧ (4*t-1) ∣ p*C+A := by
  constructor
  · rintro ⟨d,m,prod,h⟩
    obtain ⟨A,C,D,ha,hc,hd,co,et,ed,_⟩ := split_parameters ht prod
    exact ⟨A,C,D,ha,hc,hd,co,et,(relation ht et).mp (ed ▸ h)⟩
  · rintro ⟨A,C,D,_,_,_,_,et,h⟩
    exact ⟨A^2*D,C^2*D,by rw [et]; ring,(relation ht et).mpr h⟩

/-- Type II witness modulus as in Murakami, Eq. (1), Hexagon 2612.00878v1.
The two auxiliary factors need not be coprime in this definition. -/
@[expose] def TypeIIWitness (p R : ℕ) : Prop :=
  R%4 = 3 ∧ ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ a*c ∣ (R+1)/4 ∧ R ∣ p*c+a

/-- The modulus corresponding to scaled denominator index t is exactly 4t−1. -/
theorem split_iff_witness {p t : ℕ} (ht : 0 < t) :
    SplitHit p t ↔ TypeIIWitness p (4*t-1) := by
  have e : (4*t-1+1)/4 = t := by omega
  constructor
  · intro hit
    obtain ⟨a,c,d,ha,hc,_,_,eq,dv⟩ := (divisor_iff_typeII_class ht).mp hit
    exact ⟨by omega,a,c,ha,hc,⟨d,e.trans eq⟩,dv⟩
  · rintro ⟨_,a,c,_,_,⟨d,hd⟩,dv⟩
    have eq := e.symm.trans hd
    exact ⟨a^2*d,c^2*d,by rw [eq]; ring,(relation ht eq).mpr dv⟩

/-- Translate a finite search limit in either direction, including B < 3.
No assumption on prime distribution enters this equivalence. -/
theorem bounded_witness_iff_split {p B : ℕ} :
    (∃ R, R ≤ B ∧ TypeIIWitness p R) ↔
      ∃ t, 0 < t ∧ t ≤ (B+1)/4 ∧ SplitHit p t := by
  constructor
  · rintro ⟨R,le,w⟩
    have mod := w.1
    refine ⟨(R+1)/4,by omega,by omega,(split_iff_witness (by omega)).mpr ?_⟩
    rwa [show 4*((R+1)/4)-1 = R by omega]
  · rintro ⟨t,pos,le,hit⟩
    exact ⟨4*t-1,by omega,(split_iff_witness pos).mp hit⟩

/-- A hit forces the Jacobi symbol of p relative to 4t−1 to be −1.
Primality is not needed. -/
theorem split_class_symbol {p t d : ℕ} (ht : 0 < t) (hd : d ∣ t^2)
    (hit : 4*t-1 ∣ p+4*d) : J((p : ℤ) | 4*t-1) = -1 := by
  have od : Odd (4*t-1) := Nat.odd_iff.mpr (by omega)
  have dp := Nat.pos_of_dvd_of_pos hd (by positivity : 0 < t^2)
  have tr := transfer (p := 1) (a := 4*t-1) (by decide) (by omega) dp hd
  have eq : J((p : ℤ) | 4*t-1) = J(-(4*(d : ℤ)) | 4*t-1) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(4*(d : ℤ)) - p = -↑(p+4*d) by push_cast; ring, dvd_neg]
    exact_mod_cast hit
  rw [eq,jacobiSym.neg _ od,ZMod.χ₄_nat_three_mod_four (by omega),
    jacobiSym.mul_left,jacobiSym.at_four od,tr,jacobiSym.one_right]
  norm_num


/-- In the prime classes under study the modulus itself must be
a quadratic nonresidue modulo p. -/
theorem split_hit_nonresidue {p t : ℕ} (hm : p%4 = 1) (ht : 0 < t)
    (hit : SplitHit p t) : J(((4*t-1 : ℕ) : ℤ) | p) = -1 := by
  obtain ⟨d,m,prod,h⟩ := hit
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) hm]
  exact split_class_symbol ht ⟨m,prod.symm⟩ h

-- Divisors in a common class have their complementary factors in a
-- common class too. Both t and 4 are units modulo q = 4t−1.
private theorem split_same_side {p t d e m n : ℕ} (ht : 0 < t)
    (h1 : d*m = t^2) (h2 : e*n = t^2)
    (x : 4*t-1 ∣ p+4*d) (y : 4*t-1 ∣ p+4*e)
    (side : d ≤ t ↔ e ≤ t) : d = e := by
  let q := 4*t-1
  have hq : q+1 = 4*t := by unfold q; omega
  have co : q.Coprime (4*t) := by
    rw [← hq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨c4,ct⟩ := Nat.coprime_mul_iff_right.mp co
  have de : d ≡ e [MOD q] := Nat.ModEq.cancel_left_of_coprime c4.gcd_eq_one
    (Nat.ModEq.add_left_cancel' p
    ((Nat.modEq_zero_iff_dvd.mpr x).trans (Nat.modEq_zero_iff_dvd.mpr y).symm))
  by_cases lo : d ≤ t
  · have le := side.mp lo
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (show d < q by omega),
      Nat.mod_eq_of_lt (show e < q by omega)] at de
  have big : t < e := by omega
  have small {a b : ℕ} (h : a*b = t^2) (ha : t < a) : b < q := by
    have : b ≤ t := by
      by_contra! h'
      have := Nat.mul_lt_mul_of_lt_of_lt ha h'
      rw [h,← pow_two] at this
      omega
    omega
  have ce := Nat.Coprime.coprime_dvd_right (show e ∣ t^2 from ⟨n,h2.symm⟩) (ct.pow_right 2)
  have mn : m ≡ n [MOD q] := by
    apply Nat.ModEq.cancel_left_of_coprime ce.gcd_eq_one
    exact (de.symm.mul_right m).trans (by rw [h1,h2])
  rw [Nat.ModEq,Nat.mod_eq_of_lt (small h1 (by omega)),Nat.mod_eq_of_lt (small h2 big)] at mn
  have pos : 0 < n := Nat.pos_of_dvd_of_pos
    (show n ∣ t^2 by rw [← h2]; exact Nat.dvd_mul_left _ _) (by positivity)
  subst m
  exact Nat.eq_of_mul_eq_mul_right pos (h1.trans h2.symm)

/-- Of three divisors passing the test at the same t, two coincide. -/
theorem split_at_most_two {p t a b c : ℕ} (ht : 0 < t)
    (ha : a ∣ t^2) (hb : b ∣ t^2) (hc : c ∣ t^2)
    (ua : 4*t-1 ∣ p+4*a) (ub : 4*t-1 ∣ p+4*b) (uc : 4*t-1 ∣ p+4*c) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  have sides : (a ≤ t ↔ b ≤ t) ∨ (a ≤ t ↔ c ≤ t) ∨ (b ≤ t ↔ c ≤ t) := by omega
  exact sides.imp (split_same_side ht hi.symm hj.symm ua ub)
    (Or.imp (split_same_side ht hi.symm hk.symm ua uc) (split_same_side ht hj.symm hk.symm ub uc))

end ErdosStraus
