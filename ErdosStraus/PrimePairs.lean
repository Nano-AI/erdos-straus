module

public import ErdosStraus.FiniteVariance
public import ErdosStraus.ReciprocalAP
public import ErdosStraus.Reduction

/-! Many disjoint pairs for almost every prime 1 modulo 24.
The finite sets of auxiliary primes are chosen before the counting limit. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

theorem prime_sample_grows : Tendsto (fun H => (Nat.primesLE H).card) atTop atTop := by
  simpa only [Nat.primesLE_card_eq_primeCounting] using Nat.tendsto_primeCounting

theorem prime_residue_limit {a M : ℕ} (pos : 0 < M) (co : a.Coprime M) :
    Tendsto (fun H => proportion (Nat.primesLE H) (fun p => p ≡ a [MOD M]))
      atTop (𝓝 (Nat.totient M : ℝ)⁻¹) := by
  let : NeZero M := ⟨pos.ne'⟩
  apply (prime_class_proportion co).congr'
  filter_upwards with H
  rw [proportion_def,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Ioc_zero,
    filter_filter]
  rfl

/-- Distinct prime moduli give independent congruence tests in the limit.
Only the PNT for the two individual moduli and their product enters. -/
theorem prime_residue_batch {F : Finset ℕ} (a : ℕ → ℕ)
    (ok : ∀ q ∈ F, q.Prime ∧ (a q).Coprime q) :
    Variance.Batch Nat.primesLE (fun q p => p ≡ a q [MOD q]) (fun q => (q.totient : ℝ)⁻¹) F := by
  constructor
  · exact fun q hq => prime_residue_limit (ok q hq).1.pos (ok q hq).2
  · intro q hq r hr ne
    obtain ⟨pq,cq⟩ := ok q hq
    obtain ⟨pr,cr⟩ := ok r hr
    have co := (Nat.coprime_primes pq pr).mpr ne
    obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder co (a q) (a r)
    have cb : b.Coprime (q*r) := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,hb.gcd_eq,
        Nat.coprime_iff_gcd_eq_one,hb'.gcd_eq]
      exact ⟨cq,cr⟩
    have lim := prime_residue_limit (Nat.mul_pos pq.pos pr.pos) cb
    rw [Nat.totient_mul co,Nat.cast_mul,mul_inv] at lim
    apply lim.congr'
    filter_upwards with H
    apply proportion_congr
    intro p _
    rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact and_congr ⟨fun e => e.trans hb,fun e => e.trans hb.symm⟩
      ⟨fun e => e.trans hb',fun e => e.trans hb'.symm⟩

/-- K pairs with their individual indices above B. Other solutions may be early. -/
@[expose] def HasPairs (p B K : ℕ) : Prop :=
  ∃ S : Fin K → Finset ℕ, (∀ i, FractionPair p B (S i)) ∧
    (univ.biUnion S).card = 6*K

/-- A family can be read as a solution as soon as at least one pair is requested. -/
theorem HasPairs.solvable {p B K : ℕ} (pairs : HasPairs p B K)
    (hp : 0 < p) (hk : 0 < K) : Solvable p := by
  obtain ⟨S,rows,_⟩ := pairs
  obtain ⟨t,x,y,z,X,Y,Z,_,_,_,pos,a,b,c,d,e,_,_,_,_,_,_,ii,_,_⟩ := rows ⟨0,hk⟩
  exact ⟨x,y,z,by omega,by omega,by omega,
    (fractions_iff hp (by omega) (by omega) (by omega)).mp ii⟩

private def target (q : ℕ) := (q-2)/3

private theorem target_unit {q : ℕ} (hp : q.Prime) (hm : q%24 = 23) :
    (target q).Coprime q := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (by unfold target; omega) (by unfold target; omega)

private theorem many_divisors {p B K : ℕ} {F : Finset ℕ} (hp : p.Prime)
    (rem : p%24 = 1) (big : 4*(F.sup id)^2 < p)
    (ok : ∀ q ∈ F, q.Prime ∧ q%24 = 23 ∧ 4*B < q)
    (hits : K ≤ (successful F (fun q n => n ≡ target q [MOD q]) p).card) :
    HasPairs p B K := by
  obtain ⟨G,sub,card⟩ := exists_subset_card_eq hits
  let q := G.orderEmbOfFin card
  have good (i : Fin K) :
      4*B < q i ∧ q i ≤ F.sup id ∧ q i%24 = 23 ∧ q i ∣ 3*p+2 := by
    have h : q i ∈ successful F (fun q n => n ≡ target q [MOD q]) p :=
      sub (G.orderEmbOfFin_mem card i)
    simp only [successful,mem_filter] at h
    obtain ⟨mem,congr⟩ := h
    obtain ⟨_,mod,gt⟩ := ok _ mem
    have eq : 3*target (q i)+2 = q i := by unfold target; omega
    have e := (congr.mul_left 3).add_right 2
    rw [eq] at e
    exact ⟨gt,le_sup (f := id) mem,mod,(e.dvd_iff (dvd_refl _)).mpr (dvd_refl _)⟩
  obtain ⟨S,pairs,count⟩ := pairs_of_divisors hp rem big q q.strictMono good
  exact ⟨S,fun i => (pairs i).fractions hp.pos,count⟩

/-- The relative number of primes 1 mod 24 without the K required pairs
tends to zero, for each fixed lower bound B on the chosen indices. -/
theorem missing_pairs_rare (B K : ℕ) :
    Tendsto (fun H => proportion (Nat.primesLE H)
      (fun p => p.Prime ∧ p%24 = 1 ∧ ¬HasPairs p B K)) atTop (𝓝 0) := by
  apply Variance.rare_of_batches prime_sample_grows (fun q p => p ≡ target q [MOD q])
    (fun q => (q.totient : ℝ)⁻¹) K
  intro R
  obtain ⟨F,ok,mass⟩ := large_reciprocal_block (4*B) R
  refine ⟨F,prime_residue_batch target (fun q hq =>
    ⟨(ok q hq).1,target_unit (ok q hq).1 (ok q hq).2.1⟩),?_,4*(F.sup id)^2,?_⟩
  · refine mass.trans_le (sum_le_sum fun q hq => ?_)
    have pos := Nat.totient_pos.mpr (ok q hq).1.pos
    have le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) le
  · rintro p big ⟨hp,rem,miss⟩
    exact lt_of_not_ge fun ge => miss (many_divisors hp rem big ok ge)

/-- Among all primes, the relative density of possible counterexamples is zero.
This gives no conclusion about any single member of the exceptional set. -/
theorem prime_exceptions_density_zero :
    Tendsto (fun H => proportion (Nat.primesLE H) (fun p => ¬Solvable p)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (missing_pairs_rare 0 1)
    (fun H => proportion_nonneg _ _) ?_
  intro H
  apply proportion_mono
  intro p mem miss
  have hp := (Nat.mem_primesLE.mp mem).2
  have mc : MordellClass (p%840) := by
    by_contra out
    exact miss (solvable_outside_mordell hp out)
  refine ⟨hp,?_,fun hit => miss (hit.solvable hp.pos (by decide))⟩
  unfold MordellClass at mc
  omega

end ErdosStraus
