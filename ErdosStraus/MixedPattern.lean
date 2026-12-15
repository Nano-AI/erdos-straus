module

public import ErdosStraus.MixedModes
import Mathlib.Tactic.Ring

/-!
Four local choices. For either partial hit the inverse residue is too
large for any factorization. The simultaneous hit uses the polynomial
pair. All four classes are units and leave p+1 prime to the product.
-/
public section
namespace ErdosStraus.Mixed.Seed
variable {x q p : ℕ}

@[expose] def Request (x q p : ℕ) : Bool → Bool → Prop
  | true, true => 4*t x ∣ p+h x
  | true, false => 4*t x ∣ p+q
  | false, true => 4*t x ∣ 1+p*q
  | false, false => p ≡ 1 [MOD 4*t x]

theorem Request.exact {U V : Bool} (r : Request x q p U V) (l : Solo x q)
    (even : 2 ∣ a x) : (Two p (t x) ↔ U = true) ∧ (One p (t x) ↔ V = true) := by
  cases U <;> cases V <;> simp
  · exact neither (Nat.zero_lt_of_lt (pt x)) r
  · exact l.one_only r
  · exact l.two_only r
  · exact shared_both.mp (shared x even r)

private theorem coprime_off (l : Solo x q) (d : t x ∣ p+q ∨ t x ∣ 1+p*q) :
    (p+1).Coprime (t x) := by
  apply Nat.coprime_of_dvd
  intro v hv dv dt
  have e : q ≡ 1 [MOD v] := by
    rcases d with d | d
    · exact Nat.ModEq.add_left_cancel' p ((dvd_trans dt d).modEq_zero_nat.trans
        dv.zero_modEq_nat)
    have f := (dvd_mul_of_dvd_left dv q).modEq_zero_nat.trans (dvd_trans dt d).zero_modEq_nat
    rw [add_mul,one_mul,add_comm (p*q)] at f
    exact Nat.ModEq.add_right_cancel' _ f
  have g := Nat.dvd_gcd (show v ∣ q-1 from e.symm.dvd') dt
  rw [l.off.gcd_eq_one] at g
  exact hv.ne_one (Nat.eq_one_of_dvd_one g)

private theorem unit_two (l : Solo x q) (d : t x ∣ p+q) : p.Coprime (t x) := by
  apply Nat.coprime_of_dvd
  intro v hv dv dt
  have g := Nat.dvd_gcd ((Nat.dvd_add_iff_right dv).mpr (dvd_trans dt d)) dt
  rw [l.coprime.gcd_eq_one] at g
  exact hv.ne_one (Nat.eq_one_of_dvd_one g)

private theorem unit_one (d : t x ∣ 1+p*q) : p.Coprime (t x) := by
  apply Nat.coprime_of_dvd
  intro v hv dv dt
  exact hv.ne_one (Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dv q)).mpr (dvd_trans dt d)))

theorem local_class (l : Solo x q) (even : 2 ∣ a x) (seven : 7 ∣ a x) (U V : Bool) :
    ∃ c : ℕ, c.Coprime (t x) ∧ ∀ p : ℕ, p ≡ 1 [MOD 4] → p ≡ c [MOD t x] →
      (p+1).Coprime (t x) ∧ Request x q p U V := by
  have co : Nat.Coprime 4 (t x) :=
    (show 2^2 = 4 by decide) ▸ ((a_t x).of_dvd_left even).pow_left 2
  have cp : Nat.Coprime 2 (t x) := (a_t x).of_dvd_left even
  have neg (z : ℕ) (le : z ≤ 4*t x) : t x ∣ 4*t x-z+z := by
    rw [Nat.sub_add_cancel le]
    exact dvd_mul_left _ _
  have rem (p : ℕ) (r : p ≡ 1 [MOD 4]) : 4 ∣ p+q ∧ 4 ∣ 1+p*q := by
    have dq : 4 ∣ 1+q := by have := l.rem; omega
    refine ⟨((r.add_right q).dvd_iff (dvd_refl _)).mpr dq,
      (((r.mul_right q).add_left 1).dvd_iff (dvd_refl _)).mpr ?_⟩
    rwa [one_mul]
  cases U <;> cases V
  · refine ⟨1,Nat.coprime_one_left _,fun p r e => ⟨?_,?_⟩⟩
    · rw [Nat.coprime_iff_gcd_eq_one,(e.add_right 1).gcd_eq]; exact cp
    exact (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨r,e⟩
  · obtain ⟨z,hi,le,eq⟩ := l.inverse
    have j : t x ∣ 1+(4*t x-z)*q := by
      apply (Nat.dvd_add_iff_left (dvd_mul_left (t x) (q+1))).mpr
      rw [show 1+(4*t x-z)*q+(q+1)*t x = (4*t x-z+z)*q by
        rw [add_mul (4*t x-z) z,mul_comm z q,eq]; ring]
      exact dvd_mul_of_dvd_left (neg z le) _
    refine ⟨4*t x-z,unit_one j,fun p r e => ?_⟩
    have d := (((e.mul_right q).add_left 1).dvd_iff (dvd_refl _)).mpr j
    exact ⟨coprime_off l (.inr d),co.mul_dvd_of_dvd_of_dvd (rem p r).2 d⟩
  · have j := neg q (by have := l.low; omega)
    refine ⟨4*t x-q,unit_two l j,fun p r e => ?_⟩
    have d := ((e.add_right q).dvd_iff (dvd_refl _)).mpr j
    exact ⟨coprime_off l (.inl d),co.mul_dvd_of_dvd_of_dvd (rem p r).1 d⟩
  · have le : h x ≤ t x+1 := ((left x).small (left_eq x)).2
    have j := neg (h x) (by have := pt x; omega)
    refine ⟨4*t x-h x,coprime_p j,fun p r e => ?_⟩
    have d := ((e.add_right (h x)).dvd_iff (dvd_refl _)).mpr j
    exact ⟨coprime_plus even seven d,divisible even r d⟩

end ErdosStraus.Mixed.Seed
