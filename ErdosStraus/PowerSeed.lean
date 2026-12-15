module

public import ErdosStraus.PowerTwist
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
Choose a divisor in a prescribed reduced residue class. The auxiliary
exponent is bounded in terms of the numerator and base alone. Nothing
in the argument requires a hypothesis on the distribution of primes
beyond Dirichlet's theorem.
-/
public section
namespace ErdosStraus.Powers
open scoped NumberTheorySymbols
variable {B m P r : ℕ}

/-- A prime in the desired progression for which the base is a nonresidue.
Twist the initial progression representative, if necessary, without
changing it modulo m. -/
theorem seed_prime (hb : 1 < B) (ns : ¬ IsSquare B) (hm : 0 < m)
    (cop : B.Coprime m) (cp : P.Coprime m) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ m ∣ P+r ∧ J((B : ℤ) | r) = -1 := by
  let a := m*(P+1)-P
  have f : P+a = m*(P+1) := by
    have := Nat.le_mul_of_pos_left (P+1) hm
    unfold a
    omega
  have da : m ∣ P+a := ⟨_,f⟩
  have ca : a.Coprime m := by
    apply Nat.coprime_of_dvd
    intro q hq qa qm
    have qp := (Nat.dvd_add_iff_left qa).mpr (dvd_trans qm da)
    exact hq.ne_one (Nat.eq_one_of_dvd_one (by rw [← cp.gcd_eq_one]; exact Nat.dvd_gcd qp qm))
  let L := 4*B*m
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨r,gt,hr,rem⟩ := Nat.forall_exists_prime_gt_and_modEq (L+2) hm.ne' ca
  have d : m ∣ P+r := ((rem.add_left P).dvd_iff (dvd_refl _)).mpr da
  have ro : Odd r := hr.odd_of_ne_two (by omega)
  have cr := hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt lp (by omega : L < r))
  have br : B.Coprime r := Nat.Coprime.coprime_dvd_left
    (show B ∣ L from dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) cr.symm
  have gc : Int.gcd (B : ℤ) r = 1 := by rw [Int.gcd_natCast_natCast]; exact br.gcd_eq_one
  rcases jacobiSym.eq_one_or_neg_one gc with pos | neg
  · obtain ⟨t,ot,tm,twist⟩ := sign_twist hb ns cop
    have nt : t ≠ 0 := by intro h; simp [h] at ot
    have bt : B.Coprime t := by
      rw [Nat.coprime_iff_gcd_eq_one,← Int.gcd_natCast_natCast]
      by_contra h
      have z := jacobiSym.eq_zero_iff.mpr ⟨nt,h⟩
      omega
    have ct : t.Coprime L := by
      have cm : t.Coprime m := by
        rw [Nat.coprime_iff_gcd_eq_one,tm.gcd_eq,Nat.gcd_one_left]
      exact ((ot.coprime_two_right.pow_right 2).mul_right bt.symm).mul_right cm
    obtain ⟨u,gu,hu,ru⟩ := Nat.forall_exists_prime_gt_and_modEq 2 lp.ne' (ct.mul_left cr)
    have um := (ru.of_dvd (dvd_mul_left m (4*B))).trans (tm.mul_right r)
    rw [one_mul] at um
    have ur : u%(4*B) = t*r%(4*B) := ru.of_dvd (dvd_mul_right _ m)
    refine ⟨u,hu,gu,((um.add_left P).dvd_iff (dvd_refl _)).mpr d,?_⟩
    rw [jacobiSym.mod_right' B (hu.odd_of_ne_two (by omega)),ur,
      ← jacobiSym.mod_right' B (ot.mul ro),jacobiSym.mul_right' _ nt hr.ne_zero,twist,pos,mul_one]
  · exact ⟨r,hr,by omega,d,neg⟩

theorem seed_exists (hb : 1 < B) (ns : ¬ IsSquare B) (hm : 0 < m)
    (cop : B.Coprime m) (cp : P.Coprime m) :
    ∃ s r : ℕ, 0 < s ∧ 1 < r ∧ r ∣ B^s+1 ∧ m ∣ P+r := by
  obtain ⟨r,hr,gt,d,neg⟩ := seed_prime hb ns hm cop cp
  have : Fact r.Prime := ⟨hr⟩
  refine ⟨r/2,r,by omega,hr.one_lt,?_,d⟩
  have e := legendreSym.eq_pow r (B : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym,neg,Int.cast_neg,Int.cast_one,Int.cast_natCast] at e
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,← e,neg_add_cancel]

/-- A single bound works for every reduced remainder P modulo m. -/
theorem bounded_seed (hb : 1 < B) (ns : ¬ IsSquare B) (hm : 0 < m)
    (cop : B.Coprime m) :
    ∃ T : ℕ, 0 < T ∧ ∀ P : ℕ, P.Coprime m →
      ∃ s r : ℕ, 0 < s ∧ s ≤ T ∧ 1 < r ∧ r ∣ B^s+1 ∧ m ∣ P+r := by
  have finite (t : ℕ) : ∃ T : ℕ, 0 < T ∧ ∀ P : ℕ, P < t → P.Coprime m →
      ∃ s r : ℕ, 0 < s ∧ s ≤ T ∧ 1 < r ∧ r ∣ B^s+1 ∧ m ∣ P+r := by
    induction t with
    | zero => exact ⟨1,by decide,fun P le => (Nat.not_lt_zero P le).elim⟩
    | succ t ih =>
      obtain ⟨T,pos,prev⟩ := ih
      by_cases h : t.Coprime m
      · obtain ⟨s,r,hs,hr,d,e⟩ := seed_exists hb ns hm cop h
        refine ⟨max T s,by omega,?_⟩
        intro P lt cp
        by_cases eq : P = t
        · exact ⟨s,r,hs,by omega,hr,d,by rwa [eq]⟩
        obtain ⟨v,w,hv,b,hw,d',e'⟩ := prev P (by omega) cp
        exact ⟨v,w,hv,by omega,hw,d',e'⟩
      · exact ⟨T,pos,fun P lt cp => prev P (by
          have : P ≠ t := by rintro rfl; contradiction
          omega) cp⟩
  obtain ⟨T,ht,all⟩ := finite m
  refine ⟨T,ht,?_⟩
  intro P cp
  have e : P%m ≡ P [MOD m] := Nat.mod_mod P m
  have c : (P%m).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one,e.gcd_eq]
    exact cp.gcd_eq_one
  obtain ⟨s,r,hs,b,hr,d,f⟩ := all (P%m) (Nat.mod_lt _ hm) c
  exact ⟨s,r,hs,b,hr,d,((e.add_right r).dvd_iff (dvd_refl _)).mp f⟩

end ErdosStraus.Powers
