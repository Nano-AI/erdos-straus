module

public import ErdosStraus.JointPairs
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Simultaneous prescription of both first indices and of a packet of
linked pairs. The infinitude result is for fixed parameters. It does
not use quantitative distribution estimates or hypotheses on zeros. -/
public section
namespace ErdosStraus.Joint
open Finset

private theorem target {T : ℕ} (rem : T%24 = 1 ∨ T%24 = 23) :
    ∃ b : ℕ, b.Coprime T ∧ T ∣ 3*b+2 := by
  have ex : ∃ b, T ∣ 3*b+2 := by
    rcases rem with h|h
    · exact ⟨(2*T-2)/3,2,by omega⟩
    · exact ⟨(T-2)/3,1,by omega⟩
  obtain ⟨b,hb⟩ := ex
  refine ⟨b,Nat.coprime_of_dvd ?_,hb⟩
  intro v hv vb vt
  have two := (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd vb 3)).mpr (dvd_trans vt hb)
  rcases (Nat.dvd_prime Nat.prime_two).mp two with h|rfl
  · exact hv.ne_one h
  · omega

private theorem target_prime {L r T : ℕ} (hl : 0 < L) (ht : 0 < T)
    (pr : r.Prime) (gt : 5 < r)
    (cr : r.Coprime L) (ct : T.Coprime L) (both : T.Coprime r)
    (rem : T%24 = 1 ∨ T%24 = 23) (N : ℕ) :
    ∃ p, Nat.Prime p ∧ N < p ∧ p ≡ 1 [MOD L] ∧ r ∣ p+3 ∧ T ∣ 3*p+2 := by
  obtain ⟨b,cb,hb⟩ := target rem
  obtain ⟨a,h1,h2⟩ := Nat.chineseRemainder cr.symm 1 (r-3)
  have ca : a.Coprime (L*r) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,h1.gcd_eq,Nat.gcd_one_left]
    · rw [Nat.coprime_iff_gcd_eq_one,h2.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
      exact (pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  obtain ⟨z,hz,hm⟩ := Nat.chineseRemainder (ct.mul_right both).symm a b
  have cz : z.Coprime (L*r*T) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,hz.gcd_eq,ca.gcd_eq_one]
    · rw [Nat.coprime_iff_gcd_eq_one,hm.gcd_eq,cb.gcd_eq_one]
  obtain ⟨p,lt,hp,e⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hl pr.pos) ht)) cz
  have ed := (e.of_dvd (dvd_mul_right (L*r) T)).trans hz
  have one := (ed.of_dvd (dvd_mul_right L r)).trans h1
  have minus := ((ed.of_dvd (dvd_mul_left r L)).trans h2).add_right 3
  rw [Nat.sub_add_cancel (by omega : 3 ≤ r)] at minus
  have div := (((e.of_dvd (dvd_mul_left T (L*r))).trans hm).mul_left 3).add_right 2
  exact ⟨p,hp,lt,one,(minus.dvd_iff (dvd_refl r)).mpr (dvd_refl r),
    (div.dvd_iff (dvd_refl T)).mpr hb⟩

/-- For any fixed admissible r and any fixed nonempty set of distinct
primes 23 mod 24 with minimum 4t−1 in (3r,5r), arbitrarily large primes
have exactly these two first indices, least Type I product r, and
2^(k−1) disjoint pairs from the k prescribed primes. -/
theorem prescribed {r t : ℕ} {S : Finset ℕ}
    (pr : r.Prime) (gt : 5 < r) (modr : r%12 = 5)
    (lo : 3*r < 4*t-1) (hi : 4*t-1 < 5*r)
    (mem : 4*t-1 ∈ S)
    (ok : ∀ q ∈ S, q.Prime ∧ q%24 = 23 ∧ 4*t-1 ≤ q) (N : ℕ) :
    ∃ p, Nat.Prime p ∧ N < p ∧ p%840 = 1 ∧
      FirstSteps p r t ∧ AtProduct r p ∧ (∀ d, AtProduct d p → r ≤ d) ∧
      PairedAt p t ∧ HasPairs p (t-1) (2^(S.card-1)) ∧ (∏ q ∈ S, q) ∣ 3*p+2 := by
  let F := (Ico 1 (4*t-1)).filter fun m => ¬r ∣ m
  let L := 840 * ∏ m ∈ F, m
  let T := ∏ q ∈ S, q
  have large : 7 < r := by omega
  have pos : 0 < L := Nat.mul_pos (by decide)
    (Finset.prod_pos fun m hm => (mem_Ico.mp (mem_filter.mp hm).1).1)
  have pT : 0 < T := Finset.prod_pos fun q hq => (ok q hq).1.pos
  have base {q : ℕ} (hq : q.Prime) (g : 7 < q) : q.Coprime 840 :=
    (hq.coprime_factorial_of_lt g).coprime_dvd_right (by decide : 840 ∣ Nat.factorial 7)
  have cr : r.Coprime L := by
    refine (base pr large).mul_right (Nat.coprime_prod_right_iff.mpr ?_)
    exact fun m h => pr.coprime_iff_not_dvd.mpr (mem_filter.mp h).2
  have ct : T.Coprime L := by
    apply Nat.Coprime.symm
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro q hq
    obtain ⟨pq,_,lb⟩ := ok q hq
    apply Nat.Coprime.symm
    refine (base pq (by omega)).mul_right (Nat.coprime_prod_right_iff.mpr ?_)
    intro m hm
    obtain ⟨low,high⟩ := mem_Ico.mp (mem_filter.mp hm).1
    exact pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt low (by omega))
  have both : T.Coprime r := by
    apply Nat.Coprime.symm
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro q hq
    obtain ⟨pq,_,lb⟩ := ok q hq
    exact (pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pr.pos (by omega))).symm
  obtain ⟨p,hp,lt,one,pin,dv⟩ := target_prime pos pT pr gt cr ct both
    (residue fun q hq => (ok q hq).2.1) (max N (max (4*t-1) (4*T^2)))
  have m840 : p%840 = 1 := Eq.trans (one.of_dvd (dvd_mul_right _ _)) (by decide)
  have member {m : ℕ} (l : 0 < m) (h : m < 4*t-1) (d : ¬r ∣ m) :
      m ∣ ∏ i ∈ F, i :=
    dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,h⟩,d⟩)
  have earlyI : ∀ s, 0 < s → s < r → ¬ProductStep p s := by
    intro s hs le
    have div : 4*s ∣ L := Nat.mul_dvd_mul (by decide : 4 ∣ 840)
      (member hs (by omega) (Nat.not_dvd_of_pos_of_lt hs le))
    exact no_product_step_at_one hs (Eq.trans (one.of_dvd div) (Nat.mod_eq_of_lt (by omega)))
  have earlyII : ∀ s, 0 < s → s < t → ¬r ∣ 4*s-1 → ¬SplitHit p s := by
    intro s hs le d
    have div : 4*s-1 ∣ L := Nat.dvd_mul_left_of_dvd (member (by omega) (by omega) d) _
    exact no_split_at_one hs (Eq.trans (one.of_dvd div) (Nat.mod_eq_of_lt (by omega)))
  obtain ⟨first,prod,pair⟩ := first_steps hp m840 pr gt modr hi (by omega) (ok _ mem).2.1
    pin (dvd_trans (dvd_prod_of_mem (fun i => i) mem) dv) earlyI earlyII
  refine ⟨p,hp,by omega,m840,first,prod,fun _ h => least_product first h,pair,?_,dv⟩
  refine many_pairs hp (by omega) mem ?_ (by change 4*T^2 < p; omega) dv
  intro q hq
  obtain ⟨pq,rem,lb⟩ := ok q hq
  exact ⟨pq,rem,by omega⟩

open Filter
open scoped Topology

/-- Prescribing both first indices is a positive-density condition for
each admissible pair. The density is unchanged when any fixed number of
further disjoint pairs is required beyond both indices. -/
theorem prescribed_density {r t : ℕ} (pr : r.Prime) (gt : 5 < r) (modr : r%12 = 5)
    (lo : 3*r < 4*t-1) (hi : 4*t-1 < 5*r) (pq : (4*t-1).Prime) (modq : (4*t-1)%24 = 23) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℕ, Tendsto (fun H => proportion (Nat.primesLE H)
      (fun p => p%840 = 1 ∧ FirstSteps p r t ∧ HasPairs p (max r t) K)) atTop (𝓝 δ) := by
  obtain ⟨p,hp,lt,one,first,_⟩ := prescribed pr gt modr lo hi
    (mem_singleton_self (4*t-1)) (by
      intro q hq
      obtain rfl := mem_singleton.mp hq
      exact ⟨pq,modq,le_rfl⟩) (4*max r t)
  refine prefix_positive (P := fun n => FirstSteps n r t) hp lt one first ?_
  intro a b h
  refine and_congr (h r (by omega) (le_max_left _ _)).2 (and_congr
    (h t (by omega) (le_max_right _ _)).1 (and_congr ?_ ?_))
  · exact forall_congr' fun s => forall_congr' fun hs => forall_congr' fun le =>
      not_congr (h s hs (le_trans le.le (le_max_left _ _))).2
  · exact forall_congr' fun s => forall_congr' fun hs => forall_congr' fun le =>
      not_congr (h s hs (le_trans le.le (le_max_right _ _))).1

end ErdosStraus.Joint
