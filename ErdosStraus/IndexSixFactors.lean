module

public import ErdosStraus.IndexSix
import Mathlib.Algebra.Field.ZMod

/-! An equivalent test using the prime factorization of m. There are two
nonidentity values in the narrow class. Each can occur at most once,
including repetitions of a single prime. -/
public section
namespace ErdosStraus

@[expose] def CubePrimes (q h m : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ m → CubeClass ((r : ZMod q)^h)

@[expose] def NarrowPrimes (q h m : ℕ) : Prop :=
  (∀ r : ℕ, r.Prime → r ∣ m → NarrowClass ((r : ZMod q)^h)) ∧
  ∀ r s : ℕ, r.Prime → s.Prime → r*s ∣ m →
    (r : ZMod q)^h = (s : ZMod q)^h → (r : ZMod q)^h = 1

namespace IndexSix
variable {q h m : ℕ} [Fact q.Prime]

private theorem cube_all (hm : 0 < m) (good : CubePrimes q h m) (d : ℕ) (dv : d ∣ m) :
    CubeClass ((d : ZMod q)^h) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases e : d = 1
    · simp [e,CubeClass]
    obtain ⟨r,hr,t,rfl⟩ := Nat.exists_prime_and_dvd e
    have dt := dvd_trans (dvd_mul_left _ _) dv
    have lt : t < r*t := by
      simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (Nat.pos_of_dvd_of_pos dt hm)
    unfold CubeClass
    rw [Nat.cast_mul,mul_pow,mul_pow,good _ hr (dvd_trans (dvd_mul_right _ _) dv),ih t lt dt,one_mul]

private theorem cyclotomic {z : ZMod q} (nz : z^3 = -1 ∧ z ≠ -1) :
    z^2-z+1 = 0 := by
  have e : (z+1)*(z^2-z+1) = 0 := by
    rw [show (z+1)*(z^2-z+1)=z^3+1 by ring,nz.1,neg_add_cancel]
  exact (mul_eq_zero.mp e).resolve_left (mt eq_neg_iff_add_eq_zero.mpr nz.2)

/-- The two distinct primitive sixth roots cancel. -/
private theorem cancel {u v : ZMod q} (hu : u^3 = -1 ∧ u ≠ -1)
    (hv : v^3 = -1 ∧ v ≠ -1) (ne : u ≠ v) : u*v = 1 := by
  have e : (u-v)*(u*v-1) = 0 := by
    rw [show (u-v)*(u*v-1)=v*(u^2-u+1)-u*(v^2-v+1) by ring,
      cyclotomic hu,cyclotomic hv,mul_zero,mul_zero,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))

private theorem narrow_all (hm : 0 < m) (good : NarrowPrimes q h m) (d : ℕ) (dv : d ∣ m) :
    (d : ZMod q)^h = 1 ∨ ∃ r : ℕ, r.Prime ∧ r ∣ d ∧ (d : ZMod q)^h = (r : ZMod q)^h := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases e : d = 1
    · left; simp [e]
    obtain ⟨r,hr,t,rfl⟩ := Nat.exists_prime_and_dvd e
    have dt := dvd_trans (dvd_mul_left _ _) dv
    have lt : t < r*t := by
      simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (Nat.pos_of_dvd_of_pos dt hm)
    rw [Nat.cast_mul,mul_pow]
    by_cases one : (r : ZMod q)^h = 1
    · rw [one,one_mul]
      rcases ih t lt dt with ht | ⟨s,hs,ds,es⟩
      · exact Or.inl ht
      · exact Or.inr ⟨s,hs,dvd_trans ds (dvd_mul_left _ _),es⟩
    rcases ih t lt dt with ht | ⟨s,hs,ds,es⟩
    · exact Or.inr ⟨r,hr,dvd_mul_right _ _,by rw [ht,mul_one]⟩
    rw [es]
    rcases good.1 s hs (dvd_trans ds dt) with e|ss
    · exact Or.inr ⟨r,hr,dvd_mul_right _ _,by rw [e,mul_one]⟩
    have rr := (good.1 r hr (dvd_trans (dvd_mul_right _ _) dv)).resolve_left one
    have pair := dvd_trans (Nat.mul_dvd_mul_left r ds) dv
    exact Or.inl (cancel rr ss (fun eq => one (good.2 r s hr hs pair eq)))

private theorem narrow_of_all (hq : 2 < q)
    (all : ∀ d : ℕ, d ∣ m → NarrowClass ((d : ZMod q)^h)) : NarrowPrimes q h m := by
  refine ⟨fun r _ => all r,?_⟩
  intro r s _ _ dv eq
  have pair := all _ dv
  rw [Nat.cast_mul,mul_pow,← eq,← sq] at pair
  rcases all r (dvd_trans (dvd_mul_right _ _) dv) with one|a
  · exact one
  rcases pair with e|e
  · exact (sq_eq_one_iff.mp e).resolve_right a.2
  · have z := e.1
    rw [← pow_mul,mul_comm (2 : ℕ),pow_mul,a.1,neg_one_sq] at z
    have bad : ((2 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_two,← one_add_one_eq_two,← eq_neg_iff_add_eq_zero]
      exact z
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq
      ((ZMod.natCast_eq_zero_iff _ _).mp bad)).elim

end IndexSix

open IndexSix in
/-- The two alternatives for divisor images are equivalent to conditions on
the prime factorization. This step is independent of any slice or exponent bound. -/
theorem index_six_factor_iff {q h m : ℕ} [Fact q.Prime] (hq : 2 < q) (hm : 0 < m) :
    ¬ ((∃ r, r ∣ m ∧ ¬CubeClass ((r : ZMod q)^h)) ∧
       (∃ s, s ∣ m ∧ ¬NarrowClass ((s : ZMod q)^h))) ↔
      CubePrimes q h m ∨ NarrowPrimes q h m := by
  constructor
  · intro miss
    by_cases c : CubePrimes q h m
    · exact Or.inl c
    unfold CubePrimes at c
    push Not at c
    obtain ⟨r,_,dr,bad⟩ := c
    right
    apply narrow_of_all hq
    intro d hd
    by_contra e
    exact miss ⟨⟨r,dr,bad⟩,⟨d,hd,e⟩⟩
  · rintro (c|e) ⟨⟨r,dr,bad⟩,⟨s,ds,other⟩⟩
    · exact bad (cube_all hm c r dr)
    apply other
    rcases narrow_all hm e s ds with one|⟨t,ht,dt,et⟩
    · exact Or.inl one
    rw [et]
    exact e.1 t ht (dvd_trans dt ds)

/-- A criterion using only prime residues and their multiplicities. -/
theorem no_slice_iff_index_six_primes {p q m a h : ℕ} [Fact q.Prime] (hp : p.Prime)
    (lt : q < p) (eq : 4*(2^a*m) = p+q) (size : q = 6*h+1)
    (ord : IsPrimitiveRoot (2 : ZMod q) h) (odd : Odd h) (short : h ≤ 2*a+1) :
    ¬Slice p (2^a*m) ↔ CubePrimes q h m ∨ NarrowPrimes q h m := by
  have hm : 0 < m := by
    by_contra! le
    rw [show m=0 by omega,mul_zero,mul_zero] at eq
    omega
  rw [index_six_iff hp lt eq size ord odd short]
  exact index_six_factor_iff (by have := odd.pos; omega) hm

end ErdosStraus
