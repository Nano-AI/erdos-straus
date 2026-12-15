module

public import ErdosStraus.PairedCount
public import Mathlib.Order.Preorder.Finite
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A formulation of the paired family in terms of unit fractions.
The excluded representations can have repeated or unordered denominators. -/
public section
namespace ErdosStraus

/-- A small multiple p*t in a representation with another multiple p*u
forces a split at t. There is no ordering assumption on x, p*t and p*u. -/
theorem split_of_two_multiples {p x t u : ℕ} (hp : p.Prime)
    (hx : 0 < x) (ht : 0 < t) (hu : 0 < u) (small : 4*t ≤ p)
    (eq : 4 / (p : ℚ) = 1 / (x : ℚ) + 1 / ((p*t : ℕ) : ℚ) + 1 / ((p*u : ℕ) : ℚ)) :
    SplitHit p t := by
  have e := (fractions_iff hp.pos hx (Nat.mul_pos hp.pos ht) (Nat.mul_pos hp.pos hu)).mp eq
  have bal : 4*(x*t*u) = p*t*u + x*u + x*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
    calc
      _ = 4*x*(p*t)*(p*u) := by ring
      _ = _ := by rw [e]; ring
  have xp : x < p := by
    by_contra! ge
    have a := Nat.mul_le_mul_right u (Nat.mul_le_mul_right t ge)
    have b := Nat.mul_le_mul_right u (Nat.le_mul_of_pos_right x ht)
    have c := Nat.le_mul_of_pos_right (x*t) hu
    have z : 0 < x*t*u := by positivity
    omega
  let q := 4*t-1
  have qt : q+1 = 4*t := by unfold q; omega
  have qs : 0 < q ∧ q < p := by unfold q; omega
  have cross : q*x*u = p*t*u + x*t := by
    have : q*x*u + x*u = 4*(x*t*u) := by
      calc
        _ = (q+1)*x*u := by ring
        _ = _ := by rw [qt]; ring
    omega
  have le : p*t ≤ q*x := Nat.le_of_mul_le_mul_right (by omega : p*t*u ≤ q*x*u) hu
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  have du : d*u = x*t := by rw [hd,add_mul] at cross; omega
  have cop : p.Coprime d := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have bad : p ∣ q*x := by rw [hd]; exact dvd_add (dvd_mul_right _ _) h
    exact (hp.dvd_mul.mp bad).elim (Nat.not_dvd_of_pos_of_lt qs.1 qs.2)
      (Nat.not_dvd_of_pos_of_lt hx xp)
  have dt : d ∣ t^2 := by
    apply cop.symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_right d t)).mpr
    have id : p*t^2 + d*t = d*(q*u) := by
      calc
        _ = (p*t+d)*t := by ring
        _ = q*(x*t) := by rw [← hd]; ring
        _ = _ := by rw [← du]; ring
    exact ⟨_,id⟩
  obtain ⟨m,dm⟩ := dt
  refine ⟨d,m,dm.symm,?_⟩
  change q ∣ p+4*d
  apply (Nat.dvd_add_iff_left (dvd_mul_right q p)).mpr
  refine ⟨4*x,?_⟩
  calc
    _ = (q+1)*p + 4*d := by ring
    _ = 4*(p*t+d) := by rw [qt]; ring
    _ = _ := by rw [← hd]; ring

/-- A pair consists of one equation of each type, indexed by the same t.
The six positive denominators are interleaved in strictly increasing order. -/
@[expose] def FractionPair (p B : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t x y z X Y Z : ℕ, B < t ∧ y = p*t ∧ 4*X+1 = p+4*t ∧
    0 < X ∧ X < x ∧ x < y ∧ y < Y ∧ Y < z ∧ z < Z ∧
    ¬p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ ¬p ∣ X ∧ ¬p ∣ Y ∧ p ∣ Z ∧
    4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) ∧
    4 / (p : ℚ) = 1 / (X : ℚ) + 1 / (Y : ℚ) + 1 / (Z : ℚ) ∧
    S = {X,x,y,Y,z,Z}

theorem DenominatorPair.fractions {p B : ℕ} {S : Finset ℕ}
    (pair : DenominatorPair p B S) (hp : 0 < p) : FractionPair p B S := by
  obtain ⟨t,x,y,z,X,Y,Z,late,ey,eX,pos,a,b,c,d,e,hx,hy,hz,hX,hY,hZ,ii,i,es⟩ := pair
  exact ⟨t,x,y,z,X,Y,Z,late,ey,eX,pos,a,b,c,d,e,hx,hy,hz,hX,hY,hZ,
    (fractions_iff hp (by omega) (by omega) (by omega)).mpr ii,
    (fractions_iff hp pos (by omega) (by omega)).mpr i,es⟩

/-- For each B,K a whole reduced arithmetic progression has this property
above a fixed threshold. No assertion about primes outside this class is needed. -/
theorem paired_fractions_in_progression (B K : ℕ) :
    ∃ a M C : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ p : ℕ, p.Prime → C < p → p ≡ a [MOD M] → p%840 = 1 ∧
      (∀ x t u : ℕ, 0 < x → 0 < t → 0 < u →
        4 / (p : ℚ) = 1 / (x : ℚ) + 1 / ((p*t : ℕ) : ℚ) + 1 / ((p*u : ℕ) : ℚ) → B < t) ∧
      ∃ S : Fin K → Finset ℕ, (∀ i, FractionPair p B (S i)) ∧
        (Finset.univ.biUnion S).card = 6*K := by
  obtain ⟨a,M,C,pos,co,all⟩ := six_per_pair_progression B K
  refine ⟨a,M,max C (4*B),pos,co,?_⟩
  intro p hp large eq
  obtain ⟨rem,miss,S,pairs,count⟩ := all p hp (by omega) eq
  refine ⟨rem,?_,S,fun i => (pairs i).fractions hp.pos,count⟩
  intro x t u hx ht hu hit
  by_contra! le
  exact miss t ht le (split_of_two_multiples hp hx ht hu (by omega) hit)

/-- For any B and K, infinitely many primes 1 mod 840 have no
representation with denominators x, p*t, p*u and 0 < t ≤ B, yet admit
K pairs of solutions whose union has exactly 6*K distinct denominators. -/
theorem infinitely_many_paired_primes (B K : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ p%840 = 1 ∧
      (∀ x t u : ℕ, 0 < x → 0 < t → 0 < u →
        4 / (p : ℚ) = 1 / (x : ℚ) + 1 / ((p*t : ℕ) : ℚ) + 1 / ((p*u : ℕ) : ℚ) → B < t) ∧
      ∃ S : Fin K → Finset ℕ, (∀ i, FractionPair p B (S i)) ∧
        (Finset.univ.biUnion S).card = 6*K} := by
  obtain ⟨a,M,C,pos,co,all⟩ := paired_fractions_in_progression B K
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,gt,hp,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N C)
    (Nat.ne_of_gt pos) co
  exact ⟨p,⟨hp,all p hp (by omega) hpm⟩,by omega⟩

end ErdosStraus
