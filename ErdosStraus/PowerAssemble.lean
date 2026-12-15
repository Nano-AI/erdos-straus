module

public import ErdosStraus.PowerDivisors
public import ErdosStraus.PowerProducts
public import ErdosStraus.PowerConstruction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Choose

/-!
Convert a finite collection of admissible indices into solutions. The
residue r modulo m can be chosen before any of the other primes. Only
one divisor of X+1 meeting the required congruence is assumed.
-/
public section
namespace ErdosStraus.Powers
open Finset
variable {B m P L M X r : ℕ} {S : Finset ℕ}

/-- Distinct indices yield the same number of distinct prime factors of
X^M+1. These primes miss every divisor r of X+1. -/
theorem select_primes (hx : 1 < X) (ho : Odd M) (dr : r ∣ X+1)
    (idx : ∀ e ∈ S, Index e ∧ e ∣ M) :
    ∃ U : Finset ℕ, U.card = S.card ∧ (∀ q ∈ U, Nat.Prime q) ∧
      r.Coprime (∏ q ∈ U, q) ∧ (∏ q ∈ U, q) ∣ X^M+1 := by
  choose f pr ord gt fac using fun e : S => (idx e e.property).1.factor hx
  have inj : Function.Injective f := by
    intro i j h
    have z := ord i
    rw [h,ord j] at z
    exact Subtype.ext (by omega)
  let U := univ.image f
  have mem (q : ℕ) (h : q ∈ U) : ∃ i : S, f i = q := by simpa [U] using h
  have primes (q : ℕ) (h : q ∈ U) : Nat.Prime q := by
    obtain ⟨i,rfl⟩ := mem q h
    exact pr i
  refine ⟨U,?_,primes,Nat.Coprime.prod_right ?_,?_⟩
  · unfold U
    rw [card_image_iff.mpr inj.injOn,card_univ,Fintype.card_coe]
  · intro q h
    obtain ⟨i,rfl⟩ := mem q h
    exact (fresh (pr i) (idx i i.property).1.1 (ord i) dr).symm
  · have sub : U ⊆ (X^M+1).primeFactors := by
      intro q h
      obtain ⟨i,rfl⟩ := mem q h
      exact Nat.mem_primeFactors.mpr ⟨pr i,dvd_trans (fac i)
        (divisor_of_odd ho (idx i i.property).2),by omega⟩
    exact dvd_trans (prod_dvd_prod_of_subset _ _ id sub) (Nat.prod_primeFactors_dvd _)

/-- The counted divisors can retain a specified residue at any
positive modulus. Later we use this at a multiple of the numerator. -/
theorem many_divisors_mod (hm : 0 < m) (hx : 1 < X) (ho : Odd M)
    (dr : r ∣ X+1) (idx : ∀ e ∈ S, Index e ∧ e ∣ M) :
    ∃ k : Fin (2^(S.card+1-m)) → ℕ, Function.Injective k ∧
      (∀ i, k i ∣ X^M+1) ∧ ∀ i, k i ≡ r [MOD m] := by
  obtain ⟨U,card,pr,cop,dv⟩ := select_primes hx ho dr idx
  let n := ∏ q ∈ U, q
  let T := fiber n (1 : ZMod m)
  have hn : 0 < n := prod_prime_pos pr
  have b : 2^(S.card+1-m) ≤ T.card := by
    rw [← card]
    exact subproducts_one hm pr
  let f : Fin (2^(S.card+1-m)) → T := fun i => T.equivFin.symm (Fin.castLE b i)
  have fi : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val T.card) (T.equivFin.symm.injective h))
  have rp := Nat.pos_of_dvd_of_pos dr (by omega)
  refine ⟨fun i => r*(f i).val,?_,?_,?_⟩
  · intro i j h
    exact fi (Subtype.ext (Nat.eq_of_mul_eq_mul_left rp h))
  · intro i
    have sub := ((mem_fiber hn).mp (f i).property).1
    exact dvd_trans (Nat.mul_dvd_mul_left _ sub)
      (cop.mul_dvd_of_dvd_of_dvd (dvd_trans dr (add_one_dvd ho)) dv)
  · intro i
    have h : (f i).val ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
      exact ((mem_fiber hn).mp (f i).property).2
    simpa only [mul_one] using h.mul_left r

/-- Keep the subproducts congruent to one, and multiply them by r.
All the resulting divisors have the required remainder. -/
theorem many_divisors (hm : 0 < m) (hx : 1 < X) (ho : Odd M)
    (dr : r ∣ X+1) (res : m ∣ P+r) (idx : ∀ e ∈ S, Index e ∧ e ∣ M) :
    ∃ k : Fin (2^(S.card+1-m)) → ℕ, Function.Injective k ∧
      (∀ i, k i ∣ X^M+1) ∧ ∀ i, m ∣ P+k i := by
  obtain ⟨k,inj,dv,rem⟩ := many_divisors_mod hm hx ho dr idx
  exact ⟨k,inj,dv,fun i => (((rem i).add_left P).dvd_iff (dvd_refl _)).mpr res⟩

/-- The denominator P may have additional factors. In particular, it
can be a power with a fixed divisor cancelled from the numerator. -/
theorem pack_of_indices {s : ℕ} (b : 1 < B) (hm : 0 < m) (hp : 0 < P)
    (hs : 0 < s) (ho : Odd M) (dr : r ∣ B^s+1) (res : m ∣ P+r)
    (room : B^(s*M+1) ∣ P) (idx : ∀ e ∈ S, Index e ∧ e ∣ M) :
    Pack B m P (2^(S.card+1-m)) := by
  have hx : 1 < B^s := b.trans_le (Nat.le_self_pow hs.ne' B)
  obtain ⟨k,inj,dv,ok⟩ := many_divisors hm hx ho dr res idx
  obtain ⟨l,hl⟩ := room
  have eq : P = (B*l)*(B^s)^M := by rw [hl,pow_succ,pow_mul]; ring
  have mp : M ≠ 0 := by intro h; simp [h] at ho
  exact pack_of_divisors b hp eq (dvd_mul_right _ _)
    (dvd_trans (dvd_pow_self _ hs.ne') (dvd_pow_self _ mp)) k inj dv ok

end ErdosStraus.Powers
