module

public import ErdosStraus.AdjacentDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The first success can be forced on the product side alone. For any
prime T = 12j+5 above 5 we arrange for the shift 3 to work at step T.
The only split modulus sharing a factor with T is 3T. -/
public section
namespace ErdosStraus
open Finset Filter
open scoped Topology

/-- At 4s−1 = 3T the two possible small divisors are 3j+2 and 7j+3.
Neither divides (9j+4)² for j positive. -/
private theorem exceptional_split {T p s : ℕ} (ht : T.Prime) (gt : 5 < T)
    (cong : T%12 = 5) (gap : 4*s-1 = 3*T) (pv : T ∣ p+3) : ¬SplitHit p s := by
  let j := T/12
  have jt : T = 12*j+5 := by unfold j; omega
  have sj : s = 9*j+4 := by omega
  have ct (c : ℕ) (lo : 0 < c) (hi : c ≤ 12) : T.gcd c = 1 :=
    (ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt lo (by omega))).gcd_eq_one
  intro hit
  obtain ⟨r,hr,le,dv,alt⟩ := (split_hit_iff_small (by omega : 0 < s)).mp hit
  have div : T ∣ 4*s-1 := by rw [gap]; exact dvd_mul_left _ _
  rcases alt with a|a
  · have c : 4*r ≡ 3 [MOD T] := Nat.ModEq.add_left_cancel' p
      ((dvd_trans div a).modEq_zero_nat.trans pv.zero_modEq_nat)
    have c' : 4*(3*j+2) ≡ 3 [MOD T] := by
      rw [show 4*(3*j+2) = T*1+3 by omega]
      exact Nat.ModEq.modulus_mul_add
    have eq := (Nat.ModEq.cancel_left_of_coprime (ct 4 (by decide) (by decide))
      (c.trans c'.symm)).eq_of_lt_of_lt (by omega) (by omega)
    have identity : s^2+12*r = 9*r*r+4 := by rw [sj,eq]; ring
    have dr : r ∣ 9*r*r+4 := identity ▸ dvd_add dv (dvd_mul_left _ _)
    have d4 : r ∣ 4 := (Nat.dvd_add_iff_right (dvd_mul_left _ _ : r ∣ 9*r*r)).mpr dr
    have := Nat.le_of_dvd (by decide : 0 < 4) d4
    omega
  · have aux : T ∣ 4*p*r+12*r := by
      rw [show 4*p*r+12*r = 4*r*(p+3) by ring]
      exact Nat.dvd_mul_left_of_dvd pv _
    have c : 12*r ≡ 1 [MOD T] := Nat.ModEq.add_left_cancel' (4*p*r)
      (aux.modEq_zero_nat.trans (dvd_trans div a).zero_modEq_nat)
    have c' : 12*(7*j+3) ≡ 1 [MOD T] := by
      rw [show 12*(7*j+3) = T*7+1 by omega]
      exact Nat.ModEq.modulus_mul_add
    have eq := (Nat.ModEq.cancel_left_of_coprime (ct 12 (by decide) (by decide))
      (c.trans c'.symm)).eq_of_lt_of_lt (by omega) (by omega)
    have identity : 49*s^2 = (81*r+18)*r+1 := by rw [sj,eq]; ring
    have dr : r ∣ (81*r+18)*r+1 := by rw [← identity]; exact Nat.dvd_mul_left_of_dvd dv _
    have d1 : r ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_left _ _ : r ∣ (81*r+18)*r)).mpr dr
    have := Nat.eq_one_of_dvd_one d1
    omega

/-- Demand p ≡ 1 at every small modulus not divisible by T, and
p ≡ −3 at T. This leaves all earlier product tests inactive. -/
private theorem product_progression {T : ℕ} (ht : T.Prime) (gt : 12 < T) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧ T ∣ p+3 ∧
      ∀ m, 1 < m → m ≤ 4*T → ¬T ∣ m → p%m = 1 := by
  let F := (Icc 1 (4*T)).filter fun m => ¬T ∣ m
  let L := 840 * ∏ m ∈ F, m
  have pos : 0 < L := Nat.mul_pos (by decide)
    (Finset.prod_pos fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1)
  have co : T.Coprime L := by
    refine Nat.coprime_mul_iff_right.mpr ⟨?_,Nat.coprime_prod_right_iff.mpr ?_⟩
    · exact (ht.coprime_factorial_of_lt (by omega : 7 < T)).coprime_dvd_right
        (by decide : 840 ∣ Nat.factorial 7)
    · intro m hm
      exact ht.coprime_iff_not_dvd.mpr (mem_filter.mp hm).2
  obtain ⟨a,h1,h2⟩ := Nat.chineseRemainder co.symm 1 (T-3)
  have ca : a.Coprime L := by
    rw [Nat.coprime_iff_gcd_eq_one,h1.gcd_eq,Nat.gcd_one_left]
  have cb : a.Coprime T := by
    rw [Nat.coprime_iff_gcd_eq_one,h2.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    exact (ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  obtain ⟨p,lt,hp,rem⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.ne_of_gt (Nat.mul_pos pos ht.pos)) (ca.mul_right cb)
  have one := (rem.of_dvd (dvd_mul_right L T)).trans h1
  have eq := ((rem.of_dvd (dvd_mul_left T L)).trans h2).add_right 3
  rw [Nat.sub_add_cancel (by omega : 3 ≤ T)] at eq
  refine ⟨p,hp,lt,Eq.trans (one.of_dvd (dvd_mul_right _ _)) (by decide),
    (eq.dvd_iff (dvd_refl T)).mpr (dvd_refl T),?_⟩
  intro m lo hi notD
  have mem : m ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,notD⟩
  have dv : m ∣ L := Nat.dvd_mul_left_of_dvd (Finset.dvd_prod_of_mem (fun i : ℕ => i) mem) _
  exact Eq.trans (one.of_dvd dv) (Nat.mod_eq_of_lt lo)

/-- The product test wins at T via D = 1 and q = 3. No split works
through T and no product works earlier. -/
theorem first_product_primes {T : ℕ} (ht : T.Prime) (gt : 5 < T)
    (cong : T%12 = 5) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧ 4*T < p ∧ 4*T ∣ p+3 ∧
      FirstAdjacent p T ∧ ¬SplitHit p T := by
  obtain ⟨p,hp,lt,one,pv,small⟩ := product_progression ht (by omega) (max N (4*T))
  have ct : T.Coprime 4 := ht.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have win : 4*T ∣ p+3 := ct.symm.mul_dvd_of_dvd_of_dvd (by omega) pv
  have hit : ProductStep p T := ⟨1,one_dvd _,3,by omega,win⟩
  have miss : ∀ s, 0 < s → s ≤ T → ¬SplitHit p s := by
    intro s hs le
    by_cases d : T ∣ 4*s-1
    · obtain ⟨k,ek⟩ := d
      have smallk : k < 4 := Nat.lt_of_mul_lt_mul_left (by omega : T*k < T*4)
      have gap : 4*s-1 = 3*T := by
        rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> omega
      exact exceptional_split ht gt cong gap pv
    · exact no_split_at_one hs (small _ (by omega) (by omega) d)
  refine ⟨p,hp,by omega,one,by omega,win,⟨.inr hit,?_⟩,miss T (by omega) le_rfl⟩
  intro s hs le early
  have nd : ¬T ∣ 4*s := fun d => Nat.not_dvd_of_pos_of_lt hs le (ct.dvd_of_dvd_mul_left d)
  exact early.elim (miss s hs le.le) (no_product_step_at_one hs (small _ (by omega) (by omega) nd))

/-- Even with K later pairs, the primes first succeeding by product
alone at this T have positive density among all primes. -/
theorem first_product_density {T : ℕ} (ht : T.Prime) (gt : 5 < T) (cong : T%12 = 5) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, Tendsto (fun H => proportion (Nat.primesLE H)
      (fun p => p%840 = 1 ∧ (FirstAdjacent p T ∧ ¬SplitHit p T) ∧ HasPairs p T K))
      atTop (𝓝 δ) := by
  obtain ⟨p,hp,_,one,big,_,hit,miss⟩ := first_product_primes ht gt cong 0
  refine prefix_positive (P := fun p => FirstAdjacent p T ∧ ¬SplitHit p T) hp big one
    ⟨hit,miss⟩ ?_
  intro a b h
  refine and_congr ?_ (not_congr (h T (by omega) le_rfl).1)
  exact and_congr (h.hit (by omega) le_rfl) (forall_congr' fun s =>
    forall_congr' fun hs => forall_congr' fun lt => not_congr (h.hit hs lt.le))

theorem unbounded_product_first (B N : ℕ) :
    ∃ p T : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧ B < T ∧ 4*T < p ∧
      4*T ∣ p+3 ∧ FirstAdjacent p T ∧ ¬SplitHit p T := by
  obtain ⟨T,gt,ht,rem⟩ := Nat.forall_exists_prime_gt_and_modEq (B+5)
    (by decide : 12 ≠ 0) (by decide : Nat.Coprime 5 12)
  obtain ⟨p,hp,lt,one,large,pv,hit,miss⟩ := first_product_primes ht (by omega)
    (Eq.trans rem (by decide)) N
  exact ⟨p,T,hp,lt,one,by omega,large,pv,hit,miss⟩

end ErdosStraus
