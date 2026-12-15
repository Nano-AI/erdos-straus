module

public import ErdosStraus.ProductSearch
public import ErdosStraus.ProductTriple
public import ErdosStraus.TypeIIWindow
public import ErdosStraus.Reduction
public import ErdosStraus.Paired
import ErdosStraus.Delayed
import ErdosStraus.Exhaustive
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Prime.Factorial

/-! Two pairs of tests at the consecutive moduli 4s−1 and 4s suffice.
To obtain an existence criterion we allow the product formula to generate
a triple in either order. The counting bijection still uses q < p. -/
public section
namespace ErdosStraus

/-- Use a divisor D of s and a divisor of 4sD+1 in the indicated class. -/
@[expose] def ProductStep (p s : ℕ) : Prop :=
  ∃ D, D ∣ s ∧ ∃ q, q ∣ 4*s*D+1 ∧ 4*s ∣ p+q

@[expose] def AdjacentHit (p s : ℕ) : Prop := SplitHit p s ∨ ProductStep p s

/-- Two congruences per small split divisor, and two fixed residues for the product test. -/
theorem adjacent_iff {p s a b : ℕ} (hs : 0 < s) (ha : a < 4*s) (hb : b < 4*s)
    (inv : a*b ≡ 1 [MOD 4*s]) (pa : 4*s ∣ p+a) :
    AdjacentHit p s ↔
      (∃ r : ℕ, 0 < r ∧ r ≤ s ∧ r ∣ s^2 ∧ ((4*s-1) ∣ p+4*r ∨ (4*s-1) ∣ 4*p*r+1)) ∨
      (a ≤ 2*s ∧ ∃ D, D ∣ s ∧ a ∣ 4*s*D+1) ∨
      (b ≤ 2*s ∧ ∃ D, D ∣ s ∧ b ∣ 4*s*D+1) := by
  have eq (q : ℕ) : 4*s ∣ p+q ↔ q ≡ a [MOD 4*s] := by
    exact ⟨fun h => Nat.ModEq.add_left_cancel' p (h.modEq_zero_nat.trans pa.zero_modEq_nat),
      fun h => ((h.add_left p).dvd_iff (dvd_refl _)).mpr pa⟩
  simp only [AdjacentHit,ProductStep,split_hit_iff_small hs,eq,two_residue_family_iff hs ha hb inv]

/-- Even a shift above p gives a representation. Counting ordered triples
would require a separate check of the order. -/
theorem product_step_solvable {p s : ℕ} (hp : 0 < p) (hs : 0 < s) (hit : ProductStep p s) :
    Solvable p := by
  obtain ⟨D,ds,q,⟨v,hv⟩,⟨u,hu⟩⟩ := hit
  have hq : 0 < q := Nat.pos_of_mul_pos_right (show 0 < q*v by omega)
  have hu' : 0 < u := Nat.pos_of_mul_pos_left (show 0 < 4*s*u by omega)
  have step : q ∣ u+p*D := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right q D)).mpr
    rw [show u+p*D+q*D = u+(p+q)*D by ring,hu,
      show u+4*s*u*D = (4*s*D+1)*u by ring,hv,mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := step
  have kp := Nat.pos_of_mul_pos_left (show 0 < q*k by omega)
  obtain ⟨c,rfl⟩ := ds
  have cp := Nat.pos_of_mul_pos_left hs
  refine ⟨D*c*u,c*u*k,p*(D*c*k),Nat.mul_pos hs hu',by positivity,
    Nat.mul_pos hp (Nat.mul_pos hs kp),?_⟩
  have eq : 4*(D*c*u)*k = p*k+(u+p*D) := by
    rw [hk,← add_mul,hu]; ring
  calc
    _ = p*(D*c*c*u*k)*(4*(D*c*u)*k) := by ring
    _ = _ := by rw [eq]; ring

private theorem product_step_of_rep {p x y z d : ℕ} (hm : p%4 = 1)
    (rep : ProductRep p d x y z) :
    ∃ s, 0 < s ∧ 2*s < p ∧ ProductStep p s := by
  obtain ⟨q,k,hq,lt,hs,dx,dq,_⟩ := rep
  have hd := Nat.pos_of_dvd_of_pos dx (pow_pos (by omega) 2)
  obtain ⟨D,ds,ed⟩ := squareStep_split hd
  have hit : AtProduct d p := ⟨hm,q,x,hq,lt,hs,dx,dq⟩
  refine ⟨_,(squareStep_spec hd).1,atProduct_step_lt hd hit,D,ds,q,?_,?_⟩
  · rw [mul_assoc,← ed]; exact dq
  · rw [← hs]; exact Nat.mul_dvd_mul_left 4 ((squareStep_iff hd _).mp dx)

theorem solvable_iff_adjacent {p : ℕ} (hp : p.Prime) (hm : p%4 = 1) :
    Solvable p ↔ ∃ s, 0 < s ∧ 2*s < p ∧ AdjacentHit p s := by
  constructor
  · intro sol
    obtain ⟨x,y,z,hx,xy,yz,eq⟩ := sorted_solution sol
    obtain ⟨_,hi⟩ := sorted_first_bounds hp.pos hx xy yz eq
    obtain ⟨a,b⟩ := ordered_strict hp hm hx xy yz eq
    have dz := carries_prime hp hm hx a b (by omega) eq
    by_cases dy : p ∣ y
    · obtain ⟨s,rfl⟩ := dy
      obtain ⟨Z,rfl⟩ := dz
      have hs := Nat.pos_of_mul_pos_left (hx.trans a)
      obtain ⟨j,hj,_,_,hit,lt⟩ := typeII_indices hp hm hx hs a (Nat.lt_of_mul_lt_mul_left b) eq
      have := Nat.mul_le_mul_right (2*s-1) (show 3 ≤ 4*j-1 by omega)
      exact ⟨s,hs,by omega,.inl hit⟩
    · obtain ⟨_,rep⟩ := typeI_triple_product hp hm (show TypeITriple p x y z from
        ⟨hx,a,b,eq,.inr ⟨dy,dz⟩⟩)
      obtain ⟨s,hs,lt,hit⟩ := product_step_of_rep hm rep
      exact ⟨s,hs,lt,.inr hit⟩
  · rintro ⟨s,hs,_,hit|hit⟩
    · exact split_hit_solvable hp.pos hs hit
    · exact product_step_solvable hp.pos hs hit

/-- A single index with consecutive moduli. Its existence for every
remaining prime is the open part of the problem. -/
theorem conjecture_iff_adjacent :
    Conjecture ↔ ∀ p : ℕ, p.Prime → MordellClass (p%840) →
      ∃ s, 0 < s ∧ 2*s < p ∧ AdjacentHit p s := by
  rw [conjecture_iff_primes]
  constructor
  · intro all p hp rem
    unfold MordellClass at rem
    exact (solvable_iff_adjacent hp (by omega)).mp (all p hp)
  · intro all p hp
    by_cases h : MordellClass (p%840)
    · have hm : p%4=1 := by unfold MordellClass at h; omega
      exact (solvable_iff_adjacent hp hm).mpr (all p hp h)
    · exact solvable_outside_mordell hp h

/-- The two inverse residues coincide at 4s−1, too large to divide as
the smaller factor of 4sD+1. -/
theorem no_product_step_at_one {p s : ℕ} (hs : 0 < s) (rem : p%(4*s) = 1) :
    ¬ProductStep p s := by
  let a := 4*s-1
  have small : a < 4*s := by unfold a; omega
  have large : 2*s < a := by unfold a; omega
  have inv : a*a ≡ 1 [MOD 4*s] := by
    have h : a+1=4*s := by unfold a; omega
    have e : a*a = (4*s)*(a-1)+1 := by
      have := Nat.sub_add_cancel (show 1 ≤ a by omega)
      rw [← h]
      calc
        _ = (a-1+1)*(a-1+1) := by rw [this]
        _ = _ := by rw [show a+1=a-1+1+1 by omega]; ring
    rw [e]; exact Nat.ModEq.modulus_mul_add
  have pa : 4*s ∣ p+a := by
    have h := (Nat.mod_modEq p (4*s)).add_right a
    rw [rem,show 1+a = 4*s by unfold a; omega] at h
    exact (h.dvd_iff (dvd_refl _)).mp (dvd_refl _)
  rintro ⟨D,ds,q,dq,pq⟩
  have qa := Nat.ModEq.add_left_cancel' p (pq.modEq_zero_nat.trans pa.zero_modEq_nat)
  rcases two_residue_cases hs ds small small inv dq qa with ⟨le,_⟩ | ⟨le,_⟩ <;> omega

/-- Prescribe the first joint success. The Type I triple at shift 4T−1
exists even though its product index must be strictly greater than T. -/
theorem first_adjacent_primes {T : ℕ} (hq : (4*T-1).Prime) (gt : 7 < 4*T-1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧ 4*T-1 < p ∧ PairedAt p T ∧
      (∀ s, 0 < s → s < T → ¬AdjacentHit p s) ∧
      (∀ s, 0 < s → s ≤ T → ¬ProductStep p s) := by
  let q := 4*T-1
  have h : q+1 = 4*T := by unfold q; omega
  have gt' : 7 < q := gt
  let L := (q+1)*Nat.factorial (q-1)
  have lp : 0 < L := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have co : L.Coprime q :=
    ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)).mul_right
      (hq.coprime_factorial_of_lt (show q-1 < q by omega))).symm
  obtain ⟨p,hp,lt,one,dv⟩ := simultaneous_prime lp (by omega : 0 < q) co (max q N)
  have all {s : ℕ} (hs : 1 < s) (le : s < q) : p%s = 1 := by
    have div : s ∣ L := Nat.dvd_mul_left_of_dvd (Nat.dvd_factorial (by omega) (by omega)) _
    exact Eq.trans (one.of_dvd div) (Nat.mod_eq_of_lt hs)
  have base : p%840 = 1 := by
    have div : 840 ∣ L := Nat.dvd_mul_left_of_dvd
      (dvd_trans (by decide : 840 ∣ Nat.factorial 8)
        (Nat.factorial_dvd_factorial (by omega))) _
    exact Eq.trans (one.of_dvd div) (by decide)
  have before : ∀ s, 0 < s → s < T → p%(4*s-1) = 1 :=
    fun _ _ _ => all (by omega) (by omega)
  have step : ∀ s, 0 < s → s ≤ T → ¬ProductStep p s := by
    intro s hs le
    apply no_product_step_at_one hs
    rcases le.eq_or_lt with rfl|lt
    · rw [← h]
      exact Eq.trans (one.of_dvd (dvd_mul_right _ _)) (Nat.mod_eq_of_lt (by omega))
    · exact all (by omega) (by omega)
  have div : 4*T ∣ p-1 := by
    rw [← h]
    exact (Nat.modEq_iff_dvd' hp.pos).mp (one.symm.of_dvd (dvd_mul_right _ _))
  have hit := first_split_of_congruences (by omega : 0 < T) before dv
  exact ⟨p,hp,by omega,base,by omega,paired_of_split hp (by omega) div hit.1,
    fun s hs le e => e.elim (hit.2 s hs le) (step s hs le.le),step⟩

/-- The exact combined search cannot be truncated at any fixed index,
even restricted to primes congruent to 1 modulo 840 with solutions. -/
theorem unbounded_adjacent_misses (B N : ℕ) :
    ∃ p T : ℕ, p.Prime ∧ N < p ∧ p%840=1 ∧ B < T ∧ 2*T < p ∧
      PairedAt p T ∧ AdjacentHit p T ∧ (∀ s, 0 < s → s < T → ¬AdjacentHit p s) := by
  obtain ⟨q,gt,hq,rem⟩ := Nat.forall_exists_prime_gt_and_modEq (4*B+7)
    (by decide : 4 ≠ 0) (by decide : Nat.Coprime 3 4)
  change q%4 = 3%4 at rem
  let T := (q+1)/4
  have eq : 4*T-1 = q := by unfold T; omega
  obtain ⟨p,hp,lt,one,large,pair,before,_⟩ := first_adjacent_primes
    (show (4*T-1).Prime by rwa [eq]) (by omega) N
  exact ⟨p,T,hp,lt,one,by omega,by omega,pair,.inl pair.1,before⟩

end ErdosStraus
