module

public import ErdosStraus.PairedTheorem

/-! Scaling always transfers the chosen solutions. Excluding *other*
two-multiple solutions requires a condition on every divisor. -/
public section
namespace ErdosStraus
open Finset

private theorem scale_fractions {p x y z k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eq : 4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) :
    4 / ((p*k : ℕ) : ℚ) = 1 / ((x*k : ℕ) : ℚ) + 1 / ((y*k : ℕ) : ℚ) +
      1 / ((z*k : ℕ) : ℚ) := by
  have e := (fractions_iff hp hx hy hz).mp eq
  apply (fractions_iff (by positivity) (by positivity) (by positivity) (by positivity)).mpr
  calc
    _ = (4*x*y*z)*k^3 := by ring
    _ = _ := by rw [e]; ring

theorem scale_fraction_pair {p B k : ℕ} {S : Finset ℕ}
    (hp : 0 < p) (hk : 0 < k) (pair : FractionPair p B S) :
    ScaledFractionPair (p*k) B k (S.image (· * k)) := by
  obtain ⟨t,x,y,z,X,Y,Z,late,ey,eX,pos,a,b,c,d,e,hx,hy,hz,hX,hY,hZ,ii,i,rfl⟩ := pair
  refine ⟨t,x*k,y*k,z*k,X*k,Y*k,Z*k,late,?_,?_,Nat.mul_pos pos hk,
    Nat.mul_lt_mul_of_pos_right a hk,Nat.mul_lt_mul_of_pos_right b hk,
    Nat.mul_lt_mul_of_pos_right c hk,Nat.mul_lt_mul_of_pos_right d hk,
    Nat.mul_lt_mul_of_pos_right e hk,
    mt (Nat.mul_dvd_mul_iff_right hk).mp hx,(Nat.mul_dvd_mul_iff_right hk).mpr hy,
    (Nat.mul_dvd_mul_iff_right hk).mpr hz,mt (Nat.mul_dvd_mul_iff_right hk).mp hX,
    mt (Nat.mul_dvd_mul_iff_right hk).mp hY,(Nat.mul_dvd_mul_iff_right hk).mpr hZ,
    scale_fractions hp hk (by omega) (by omega) (by omega) ii,
    scale_fractions hp hk pos (by omega) (by omega) i,?_⟩
  · rw [ey]; ring
  · rw [mul_one] at eX
    calc
      _ = (4*X+1)*k := by ring
      _ = _ := by rw [eX]; ring
  · simp only [image_insert,image_singleton]

/-- Every positive multiple inherits 2K solutions with 6K distinct
denominators. No restriction on the other prime factors is needed. -/
theorem paired_on_multiples {p B K : ℕ} (hp : 0 < p) (good : PairedProperty p B K)
    (k : ℕ) (hk : 0 < k) :
    ∃ S : Fin K → Finset ℕ, (∀ i, ScaledFractionPair (p*k) B k (S i)) ∧
      (univ.biUnion S).card = 6*K := by
  obtain ⟨_,_,S,pairs,count⟩ := good
  refine ⟨fun i => (S i).image (· * k),fun i => scale_fraction_pair hp hk (pairs i),?_⟩
  rw [← biUnion_image,card_image_of_injective _ (fun _ _ => Nat.eq_of_mul_eq_mul_right hk),count]

private theorem delay_residues_of_prime_factors {n B : ℕ} (hn : 0 < n)
    (factors : ∀ p : ℕ, p.Prime → p ∣ n → DelayResidues p B) :
    DelayResidues n B := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => exact fun j hj _ => Nat.mod_eq_of_lt (by omega)
  | prime p hp => exact factors p hp (dvd_refl _)
  | mul a b ia ib =>
    have ha := ia (Nat.pos_of_mul_pos_right hn)
      (fun p hp hd => factors p hp (dvd_mul_of_dvd_left hd b))
    have hb := ib (Nat.pos_of_mul_pos_left hn)
      (fun p hp hd => factors p hp (dvd_mul_of_dvd_right hd a))
    intro j hj le
    rw [Nat.mul_mod, ha j hj le, hb j hj le, one_mul,Nat.mod_eq_of_lt (by omega)]

/-- All divisors have residue 1 at every excluded index. -/
theorem late_of_prime_factors {n B : ℕ} (hn : 0 < n)
    (factors : ∀ p : ℕ, p.Prime → p ∣ n → DelayResidues p B) : LateMultiples n B := by
  apply (late_multiples_iff hn).mpr
  intro m hd t ht le
  have res : DelayResidues m B := delay_residues_of_prime_factors (Nat.pos_of_dvd_of_pos hd hn)
    (fun p hp dv => factors p hp (dvd_trans dv hd))
  exact no_split_at_one ht (res t ht le)

/-- Every nonempty product of primes from a single progression above
the cutoff retains both the delay and the disjoint pairs. Repetitions are allowed. -/
theorem paired_products_in_progression (B K : ℕ) :
    ∃ a M C : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ n : ℕ, 1 < n → (∀ p : ℕ, p.Prime → p ∣ n → C < p ∧ p ≡ a [MOD M]) →
      LateMultiples n B ∧
      ∃ k : ℕ, 0 < k ∧ ∃ S : Fin K → Finset ℕ,
        (∀ i, ScaledFractionPair n B k (S i)) ∧ (univ.biUnion S).card = 6*K := by
  obtain ⟨a,M,C,pos,co,all⟩ := paired_fractions_in_progression B K
  refine ⟨a,M,C,pos,co,?_⟩
  intro n hn factors
  have good (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :=
    all p hp (factors p hp hd).1 (factors p hp hd).2
  refine ⟨late_of_prime_factors (by omega) (fun p hp hd => (good p hp hd).1),?_⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have pair := (good p hp hd).2
  obtain ⟨k,rfl⟩ := hd
  have hk := Nat.pos_of_mul_pos_left (show 0 < p*k by omega)
  exact ⟨k,hk,paired_on_multiples hp.pos pair k hk⟩

/-- The first index works exactly when there is a divisor 2 modulo 3. -/
theorem first_multiple_iff {n : ℕ} (hn : 0 < n) :
    TwoMultiples n 1 ↔ ∃ m : ℕ, m ∣ n ∧ m % 3 = 2 := by
  rw [two_multiples_iff_divisor_split hn (by decide)]
  constructor
  · rintro ⟨m,hd,d,v,eq,hit⟩
    have h : d = 1 := Nat.eq_one_of_dvd_one ⟨v,by simpa using eq.symm⟩
    subst d
    change 3 ∣ m + 4 at hit
    exact ⟨m,hd,by omega⟩
  · rintro ⟨m,hd,rem⟩
    exact ⟨m,hd,1,1,rfl,show 3 ∣ m+4 by omega⟩

/-- Doubling any positive input creates a representation at t=1.
This illustrates why the unrestricted scaling theorem only transfers existence. -/
theorem early_when_even {k : ℕ} (hk : 0 < k) : TwoMultiples (2*k) 1 := by
  apply (two_multiples_iff_divisor_split (by positivity) (by decide)).mpr
  exact ⟨2,dvd_mul_right _ _,1,1,by decide⟩

end ErdosStraus
