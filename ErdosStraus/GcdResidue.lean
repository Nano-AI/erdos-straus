module

public import ErdosStraus.GcdFactor
public import ErdosStraus.TowerSupply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Choose the residue of an auxiliary prime q first. For Type I the
quadratic in p has a nonzero root modulo q precisely because of the
sign condition on g. Type II only needs a linear congruence.
-/
public section
namespace ErdosStraus.GcdProfile
open scoped NumberTheorySymbols

variable {v : Bool} {p g a u q r t B : ℕ}

/-- As in the shared-product results, true means Type II. -/
@[expose] def left (p : ℕ) (v : Bool) := if v then p else 1
@[expose] def right (p : ℕ) (v : Bool) := if v then 1 else p
@[expose] def Allowed (p g : ℕ) (v : Bool) : Prop := v = true ∨ J((g : ℤ) | p) = -1

theorem weights (p : ℕ) (v : Bool) : Flip.Weights p (left p v) (right p v) := by
  cases v
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

theorem Data.allowed (r : Data p (left p v) (right p v) g a b c) (hm : p%4 = 1) :
    Allowed p g v := by
  cases v
  · exact .inr (Data.sign r hm)
  · exact .inl rfl

theorem allowed_class (hm : p%4 = 1) (rem : p ≡ r [MOD 4*g*a*a]) :
    r%4 = 1 ∧ (Allowed p g v ↔ Allowed r g v) := by
  have e := rem.of_dvd (show 4*g ∣ 4*g*a*a from dvd_trans (dvd_mul_right _ a)
    (dvd_mul_right _ a))
  have e' := e.of_dvd (dvd_mul_right 4 g)
  have hr : r%4 = 1 := (show p%4 = r%4 from e').symm.trans hm
  refine ⟨hr,or_congr_right ?_⟩
  rw [jacobiSym.mod_right' g (Nat.odd_iff.mpr (by omega : p%2 = 1)),
    jacobiSym.mod_right' g (Nat.odd_iff.mpr (by omega : r%2 = 1)),show p%(4*g)=r%(4*g) from e]

theorem class_exists (pg : 0 < g) (pa : 0 < a) (unit : B.Coprime (4*g*a)) (u : ℕ) :
    ∃ z, z.Coprime (4*g*a*a) ∧ z+B ≡ 4*g*a*u [MOD 4*g*a*a] := by
  let L := 4*g*a
  have pos : 0 < L*a := by unfold L; positivity
  obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le (show B ≤ L*u+L*a*B by
    have := Nat.le_mul_of_pos_left B pos
    omega)
  have eq : z+B = L*u+L*a*B := by omega
  have cp : z.Coprime L := by
    apply Nat.coprime_of_dvd
    intro s pr dz dl
    have dv : s ∣ z+B := by
      rw [eq]
      exact dvd_add (dvd_mul_of_dvd_left dl _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dl _) _)
    have db := (Nat.dvd_add_iff_right dz).mpr dv
    exact pr.ne_one (Nat.eq_one_of_dvd_one (by rw [← unit.gcd_eq_one]; exact Nat.dvd_gcd db dl))
  refine ⟨z,cp.mul_right (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) cp),?_⟩
  rw [eq]
  simpa only [add_zero] using ((dvd_mul_right (L*a) B).modEq_zero_nat.add_left (L*u))

theorem root (pg : 0 < g) (pa : 0 < a) (hm : r%4 = 1) (hq : q.Prime)
    (lt : 4*g*a*a < q) (dv : 4*g ∣ r+q) (neg : J((g : ℤ) | r) = -1) :
    ∃ t, t.Coprime q ∧ q ∣ t^2+4*g*a*a := by
  obtain ⟨w,ew⟩ := dv
  have sum : 4*(g*w) = r+q := by rw [← mul_assoc,ew]
  have three : q%4 = 3 := by omega
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  have cp := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) lt)
  have ca := Nat.Coprime.coprime_dvd_left (dvd_mul_left a (4*g*a)) cp.symm
  have gc : Int.gcd (a : ℤ) q = 1 := by rw [Int.gcd_natCast_natCast]; exact ca.gcd_eq_one
  have ng := transfer hm sum pg (dvd_pow (dvd_mul_right g w) (by decide : (2 : ℕ) ≠ 0))
  have sign : J((-↑(4*g*a*a : ℕ) : ℤ) | q) = 1 := by
    rw [show 4*g*a*a = 4*g*a^2 by ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
      jacobiSym.neg _ odd,ZMod.χ₄_nat_three_mod_four three,jacobiSym.mul_left,
      jacobiSym.sq_one' gc,jacobiSym.mul_left,jacobiSym.at_four odd,ng,neg]
    decide
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one sign
  have div : q ∣ x.val^2+4*g*a*a := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,pow_two,
      ← hx,Int.cast_neg,Int.cast_natCast,neg_add_cancel]
  refine ⟨x.val,hq.coprime_iff_not_dvd.mpr ?_ |>.symm,div⟩
  intro z
  exact (Nat.not_dvd_of_pos_of_lt (by positivity) lt)
    ((Nat.dvd_add_iff_right (dvd_pow z (by decide : (2 : ℕ) ≠ 0))).mpr div)

theorem choose_class (pg : 0 < g) (pa : 0 < a) (hm : r%4 = 1)
    (cp : r.Coprime (4*g*a*a)) (al : Allowed r g v) (u : ℕ) :
    ∃ z, z.Coprime (4*g*a*a) ∧ ∀ q, q.Prime → 4*g*a*a < q → q ≡ z [MOD 4*g*a*a] →
      ∃ t, t.Coprime q ∧ ∀ p, p ≡ r [MOD 4*g*a*a] → p ≡ t [MOD q] →
        Test (left p v) (right p v) g a u q := by
  have unit : (right r v).Coprime (4*g*a) := by
    cases v
    · exact Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) cp
    · exact Nat.coprime_one_left _
  obtain ⟨z,cz,ez⟩ := class_exists pg pa unit u
  refine ⟨z,cz,fun q hq lt rem => ?_⟩
  have r0 := (rem.add_right (right r v)).trans ez
  have eq : ∀ p, p ≡ r [MOD 4*g*a*a] → q+right p v ≡ 4*g*a*u [MOD 4*g*a*a] := by
    intro p h
    apply Nat.ModEq.trans _ r0
    cases v
    · exact h.add_left q
    · rfl
  cases v
  · have dv : 4*g ∣ r+q := by
      rw [add_comm]
      exact (r0.dvd_iff (dvd_trans (dvd_mul_right (4*g) a) (dvd_mul_right _ _))).mpr
        (dvd_trans (dvd_mul_right (4*g) a) (dvd_mul_right _ _))
    obtain ⟨t,ct,dt⟩ := root pg pa hm hq lt dv (al.resolve_left (by decide))
    refine ⟨t,ct,fun p rp ep => ⟨?_,eq p rp⟩⟩
    change q ∣ p^2 + 4*g*a*(1*a)
    rw [one_mul]
    exact (((ep.pow 2).add_right _).dvd_iff (dvd_refl _)).mpr dt
  · obtain ⟨t,ct,dt⟩ := Tower.residue_target (by positivity) hq lt
    refine ⟨t,ct,fun p rp ep => ⟨?_,eq p rp⟩⟩
    change q ∣ 1^2 + 4*g*a*(p*a)
    rw [show 1^2 + 4*g*a*(p*a) = 4*g*a*a*p+1 by ring]
    exact (((ep.mul_left _).add_right 1).dvd_iff (dvd_refl _)).mpr dt

end ErdosStraus.GcdProfile
