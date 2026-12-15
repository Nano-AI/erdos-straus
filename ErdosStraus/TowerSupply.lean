module

public import ErdosStraus.TowerTable
public import ErdosStraus.PrimePairs

/-!
For one reduced residue, take primes q in a progression that imposes both
conditions on q. For each such q the event q ∣ vp+1 is a single reduced
class for p. The finite variance argument then supplies K choices at once
outside a set of relative density zero.
-/
public section
noncomputable section
namespace ErdosStraus.Tower
open Finset Filter
open scoped Topology

variable {a q v L K p M : ℕ}

private theorem negative (pos : 0 < M) (ca : a.Coprime M) :
    ∃ r, M ∣ a+r ∧ r.Coprime M := by
  let r := M*(a+1)-a
  have h : a+r = M*(a+1) := by
    have := Nat.le_mul_of_pos_left (a+1) pos
    unfold r
    omega
  have dr : M ∣ a+r := ⟨_,h⟩
  refine ⟨r,dr,?_⟩
  apply Nat.coprime_of_dvd
  intro l hl lr lm
  have la := (Nat.dvd_add_iff_left lr).mpr (dvd_trans lm dr)
  exact hl.ne_one (Nat.eq_one_of_dvd_one (by rw [← ca.gcd_eq_one]; exact Nat.dvd_gcd la lm))

private theorem batch (pos : 0 < M) (ca : a.Coprime M) (B : ℕ) (R : ℝ) :
    ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ B < q ∧ M ∣ a+q ∧ q ≡ 1 [MOD 2*M+1]) ∧
      R < ∑ q ∈ F, (q.totient : ℝ)⁻¹ := by
  obtain ⟨r,dr,cr⟩ := negative pos ca
  have co : M.Coprime (2*M+1) := (Nat.coprime_mul_right_add_right _ _ _).mpr
    (Nat.coprime_one_right _)
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder co r 1
  have cb : b.Coprime (M*(2*M+1)) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,hb.gcd_eq,
      Nat.coprime_iff_gcd_eq_one,hb'.gcd_eq,Nat.gcd_one_left]
    exact ⟨cr.gcd_eq_one,rfl⟩
  obtain ⟨F,ok,mass⟩ := large_reciprocal_block_ap (by positivity : 0 < M*(2*M+1)) cb B R
  refine ⟨F,?_,mass.trans_le (sum_le_sum fun q hq => ?_)⟩
  · intro q hq
    obtain ⟨prime,rem,big⟩ := ok q hq
    have h := (rem.of_dvd (dvd_mul_right _ _)).trans hb
    exact ⟨prime,big,((h.add_left a).dvd_iff (dvd_refl _)).mpr dr,
      (rem.of_dvd (dvd_mul_left _ _)).trans hb'⟩
  · have h := Nat.totient_pos.mpr (ok q hq).1.pos
    have le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) le

theorem residue_target (hv : 0 < v) (hp : q.Prime) (lt : v < q) :
    ∃ t : ℕ, t.Coprime q ∧ q ∣ v*t+1 := by
  have c := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hv lt)
  obtain ⟨b,r,s⟩ := Nat.chineseRemainder c (q-1) 0
  obtain ⟨t,et⟩ := Nat.modEq_zero_iff_dvd.mp s
  have h := r.add_right 1
  rw [Nat.sub_add_cancel hp.pos,et] at h
  have dv := (h.dvd_iff (dvd_refl _)).mpr (dvd_refl q)
  refine ⟨t,(hp.coprime_iff_not_dvd.mpr ?_).symm,dv⟩
  intro d
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_right d v)).mpr dv))

private def target (v q : ℕ) : ℕ := by
  classical
  exact if h : 0 < v ∧ q.Prime ∧ v < q then
    (residue_target h.1 h.2.1 h.2.2).choose else 0

private theorem target_ok (hv : 0 < v) (hp : q.Prime) (lt : v < q) :
    (target v q).Coprime q ∧ q ∣ v*target v q+1 := by
  rw [target,dite_eq_left (show 0 < v ∧ q.Prime ∧ v < q from ⟨hv,hp,lt⟩)]
  exact (residue_target hv hp lt).choose_spec

private theorem supply_of_hits {F : Finset ℕ} (hl : 0 < L) (hv : 0 < v)
    (ok : ∀ q ∈ F, q.Prime ∧ 2*L*(v+1) < q ∧ v*L ∣ a+q ∧ q ≡ 1 [MOD 2*(v*L)+1])
    (big : L*F.sup id+1 < p)
    (hits : K ≤ (successful F (fun q n => n ≡ target v q [MOD q]) p).card) :
    Supply p L v K a := by
  obtain ⟨G,sub,card⟩ := exists_subset_card_eq hits
  let q := G.orderEmbOfFin card
  refine ⟨q,q.injective,fun i => ?_⟩
  have h : q i ∈ successful F (fun q n => n ≡ target v q [MOD q]) p :=
    sub (G.orderEmbOfFin_mem card i)
  simp only [successful,mem_filter] at h
  obtain ⟨mem,rem⟩ := h
  obtain ⟨prime,lo,d,a'⟩ := ok _ mem
  have vl : v < q i := by
    have := Nat.le_mul_of_pos_left (v+1) (show 0 < 2*L by omega)
    omega
  have r := (rem.mul_left v).add_right 1
  have hi := Nat.mul_le_mul_left L (show q i ≤ F.sup id from le_sup (f := id) mem)
  exact ⟨lo,by omega,(r.dvd_iff (dvd_refl _)).mpr (target_ok hv prime vl).2,d,a'⟩

theorem missing_supply_rare (hl : 0 < L) (hv : 0 < v) (ca : a.Coprime (v*L)) (K : ℕ) :
    Tendsto (fun H => proportion (Nat.primesLE H) (fun p => ¬Supply p L v K a))
      atTop (𝓝 0) := by
  apply Variance.rare_of_batches prime_sample_grows (fun q p => p ≡ target v q [MOD q])
    (fun q => (q.totient : ℝ)⁻¹) K
  intro R
  obtain ⟨F,ok,mass⟩ := batch (Nat.mul_pos hv hl) ca (2*L*(v+1)) R
  refine ⟨F,prime_residue_batch (target v) ?_,mass,L*F.sup id+1,?_⟩
  · intro q hq
    obtain ⟨prime,lo,_⟩ := ok q hq
    have := Nat.le_mul_of_pos_left (v+1) (show 0 < 2*L by omega)
    exact ⟨prime,(target_ok hv prime (by omega)).1⟩
  · intro p big miss
    exact lt_of_not_ge fun hits => miss (supply_of_hits hl hv ok big hits)

end ErdosStraus.Tower
