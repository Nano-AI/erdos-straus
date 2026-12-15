module

public import ErdosStraus.PairedRanges
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Many Type I and Type II solutions beyond an arbitrary initial
interval of failed splits. Only Dirichlet's theorem is needed. -/
public section
namespace ErdosStraus

-- Prescribe p = 1 mod L and Q | 3p+2 simultaneously.
private theorem paired_class {L Q : ℕ} (hq : Q%24 = 23)
    (co : L.Coprime Q) :
    ∃ a : ℕ, a.Coprime (L*Q) ∧
      ∀ p : ℕ, p ≡ a [MOD L*Q] → p ≡ 1 [MOD L] ∧ Q ∣ p*3+2 := by
  let r := (Q-2)/3
  have eq : 3*r+2 = Q := by unfold r; omega
  have cr : r.Coprime Q := by
    rw [← eq,Nat.coprime_mul_right_add_right,Nat.coprime_two_right]
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨a,h1,h2⟩ := Nat.chineseRemainder co 1 r
  have ca : a.Coprime L := by
    rw [Nat.coprime_iff_gcd_eq_one,h1.gcd_eq,Nat.gcd_one_left]
  have cb : a.Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one,h2.gcd_eq]; exact cr
  refine ⟨a,ca.mul_right cb,?_⟩
  intro p rem
  refine ⟨(rem.of_dvd (dvd_mul_right L Q)).trans h1,?_⟩
  have e := (((rem.of_dvd (dvd_mul_left Q L)).trans h2).mul_right 3).add_right 2
  rw [mul_comm r,eq] at e
  exact (e.dvd_iff (dvd_refl Q)).mpr (dvd_refl Q)

/-- A single reduced residue class works for every sufficiently large prime
in it. The modulus and the bound T depend on B,K only. -/
theorem paired_progression (B K : ℕ) :
    ∃ a M T : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ p : ℕ, p.Prime → 4*T^3 < p → p ≡ a [MOD M] → p%840 = 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ B → p % (4*j-1) = 1) ∧
      (∀ j : ℕ, 0 < j → j ≤ B → ¬ SplitHit p j) ∧
      ∃ t b : Fin K → ℕ, StrictMono t ∧
        (∀ i, B < t i ∧ 4*t i-1 ≤ T ∧ PairedAt p (t i) ∧
          (4*t i-1)%24 = 23 ∧ (4*t i-1)*b i = 3*p+2) ∧
        ∀ i j, i < j → Disjoint (PairedRanges.row p (4*t i-1) (b i))
          (PairedRanges.row p (4*t j-1) (b j)) := by
  let L := Nat.factorial (4*B+840)
  let R := 24*L-1
  let Q := R^(2*K+1)
  have hl : 0 < L := Nat.factorial_pos _
  have hr : 1 < R := by unfold R; omega
  have mod (n : ℕ) : R^(2*n+1)%24 = 23 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (R^2),
      show R^2%24 = 1 by rw [Nat.pow_mod,show R%24 = 23 by unfold R; omega],
      one_pow,show R%24 = 23 by unfold R; omega]
    decide
  have hq : Q%24 = 23 := mod K
  have co : L.Coprime R := by
    have cs : R.Coprime (R+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [show R+1 = 24*L by unfold R; omega] at cs
    exact (Nat.coprime_mul_iff_right.mp cs).2.symm
  obtain ⟨a,unit,cls⟩ := paired_class hq (co.pow_right _)
  refine ⟨a,L*Q,Q,Nat.mul_pos hl (by omega),unit,?_⟩
  intro p hp gt class_p
  obtain ⟨one,dv⟩ := cls p class_p
  have rem {u : ℕ} (lo : 1 < u) (hi : u ≤ 4*B+840) : p%u = 1 := by
    have h : p%u = 1%u := one.of_dvd (Nat.dvd_factorial (by omega) hi)
    exact h.trans (Nat.mod_eq_of_lt lo)
  have misses (j : ℕ) (pos : 0 < j) (le : j ≤ B) : ¬ SplitHit p j :=
    no_split_at_one pos (rem (by omega) (by omega))
  have step : 24 ∣ p-1 := by
    have := rem (by decide : 1 < 24) (by omega)
    omega
  have qp : Q < p := by
    have := Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 1 ≤ 3)
    rw [pow_one] at this; omega
  let t (i : Fin K) := (R^(2*i.val+1)+1)/4
  have inc : StrictMono t := by
    intro i j ij
    have h : R^(2*i.val+1) < R^(2*j.val+1) :=
      Nat.pow_lt_pow_right hr (by change i.val < j.val at ij; omega)
    have := mod i.val
    have := mod j.val
    unfold t; omega
  have factors (i : Fin K) : ∃ b : ℕ, B < t i ∧ 4*t i-1 ≤ Q ∧ PairedAt p (t i) ∧
      (4*t i-1)%24 = 23 ∧ (4*t i-1)*b = 3*p+2 := by
    let q := R^(2*i.val+1)
    have mq : q%24 = 23 := mod i.val
    have d : q ∣ Q := pow_dvd_pow R (by have := i.isLt; omega)
    have le := Nat.le_of_dvd (by omega : 0 < Q) d
    have eq : 4*t i = q+1 := by change 4*((q+1)/4) = q+1; omega
    have hit : PairedAt p (t i) := paired_of_factor hp
      (by decide : 0 < 2) (by decide : 0 < 3) (by omega) (by omega) (by omega)
      step (by rw [show 4*t i-1 = q by omega]; exact dvd_trans d dv)
    obtain ⟨b,eb⟩ := dvd_trans d dv
    rw [mul_comm p 3] at eb
    refine ⟨b,?_,by omega,hit,by omega,by rw [show 4*t i-1 = q by omega,← eb]⟩
    by_contra! early
    exact (misses _ (by omega) early) hit.1
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice factors
  refine ⟨rem (by decide) (by omega),fun j hj le => rem (by omega) (by omega),
    misses,t,b,inc,hb,?_⟩
  intro i j ij
  have h := inc ij
  have big : 4*Q^2 < p := lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 2 ≤ 3)))
    (by omega)
  obtain ⟨_,li,_,mi,ei⟩ := hb i
  obtain ⟨_,lj,_,mj,ej⟩ := hb j
  exact PairedRanges.rows_disjoint big (by omega) li ei (by omega) lj ej (by omega)

/-- For arbitrary B,K,N there is a prime above N with no split up to B,
yet K paired indices later. The bound 4T³ < p permits use of split_disjoint.
Only the scaled-denominator search is required to miss through B. -/
theorem many_paired_after_misses (B K N : ℕ) :
    ∃ p T : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧ 4*T^3 < p ∧
      (∀ j : ℕ, 0 < j → j ≤ B → ¬ SplitHit p j) ∧
      ∃ t b : Fin K → ℕ, StrictMono t ∧
        (∀ i, B < t i ∧ 4*t i-1 ≤ T ∧ PairedAt p (t i) ∧
          (4*t i-1)%24 = 23 ∧ (4*t i-1)*b i = 3*p+2) ∧
        ∀ i j, i < j → Disjoint (PairedRanges.row p (4*t i-1) (b i))
          (PairedRanges.row p (4*t j-1) (b j)) := by
  obtain ⟨a,M,T,pos,co,all⟩ := paired_progression B K
  obtain ⟨p,gt,hp,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N (4*T^3))
    (Nat.ne_of_gt pos) co
  obtain ⟨r,_,rest⟩ := all p hp (by omega) hpm
  exact ⟨p,T,hp,by omega,r,by omega,rest⟩

end ErdosStraus
