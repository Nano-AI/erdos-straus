module

public import ErdosStraus.JointLocal
public import ErdosStraus.PrimePairs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset

/-! Products of an odd number of primes congruent to 23 modulo 24.
A distinguished prime provides the choice of parity for every subset
of the others. Unique factorization recovers the subset. -/
public section
namespace ErdosStraus.Joint
open Finset

theorem residue {S : Finset ℕ} (ok : ∀ q ∈ S, q%24 = 23) :
    (∏ q ∈ S, q)%24 = 1 ∨ (∏ q ∈ S, q)%24 = 23 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S nq ih =>
    rw [prod_insert nq,Nat.mul_mod,ok q (mem_insert_self q S)]
    rcases ih (fun r hr => ok r (mem_insert_of_mem hr)) with h|h <;> rw [h] <;> decide

private def select (q : ℕ) (U : Finset ℕ) : Finset ℕ :=
  if (∏ a ∈ U, a)%24 = 23 then U else insert q U

private theorem select_erase {q : ℕ} {U : Finset ℕ} (h : q ∉ U) :
    (select q U).erase q = U := by
  unfold select
  split
  · exact erase_eq_of_notMem h
  · exact erase_insert h

private theorem select_spec {B q : ℕ} {S U : Finset ℕ} (mem : q ∈ S)
    (ok : ∀ r ∈ S, r.Prime ∧ r%24 = 23 ∧ 4*B < r) (hu : U ⊆ S.erase q) :
    select q U ⊆ S ∧ (∏ a ∈ select q U, a)%24 = 23 ∧ 4*B < ∏ a ∈ select q U, a := by
  have nm : q ∉ U := fun h => (mem_erase.mp (hu h)).1 rfl
  have sub := hu.trans (erase_subset q S)
  have su : select q U ⊆ S := by
    unfold select
    split
    · exact sub
    · exact insert_subset mem sub
  have r23 : (∏ a ∈ select q U, a)%24 = 23 := by
    unfold select
    split
    · assumption
    · have rem := (residue (S := U) (fun r hr => (ok r (sub hr)).2.1)).resolve_right (by assumption)
      rw [prod_insert nm,Nat.mul_mod,(ok q mem).2.1,rem]
  have ne : (select q U).Nonempty := by
    by_contra! e
    rw [e,prod_empty] at r23
    omega
  obtain ⟨r,hr⟩ := ne
  have pos : 0 < ∏ a ∈ select q U, a :=
    Finset.prod_pos (fun a ha => (ok a (su ha)).1.pos)
  exact ⟨su,r23,(ok r (su hr)).2.2.trans_le
    (Nat.le_of_dvd pos (dvd_prod_of_mem (fun i => i) hr))⟩

/-- k distinct prime factors above 4B give 2^(k−1) different divisors
above 4B in the required residue class. No coprimality of the divisors
with each other is required by the separation argument. -/
theorem many_divisors {B q : ℕ} {S : Finset ℕ} (mem : q ∈ S)
    (ok : ∀ r ∈ S, r.Prime ∧ r%24 = 23 ∧ 4*B < r) :
    ∃ G : Finset ℕ, G.card = 2^(S.card-1) ∧
      ∀ d ∈ G, 4*B < d ∧ d%24 = 23 ∧ d ∣ ∏ a ∈ S, a := by
  let f (U : Finset ℕ) := ∏ a ∈ select q U, a
  have recover {U : Finset ℕ} (hu : U ∈ (S.erase q).powerset) :
      (f U).primeFactors.erase q = U := by
    have sub := (select_spec mem ok (mem_powerset.mp hu)).1
    unfold f
    rw [Nat.primeFactors_prod (fun r hr => (ok r (sub hr)).1)]
    exact select_erase (fun h => (mem_erase.mp (mem_powerset.mp hu h)).1 rfl)
  refine ⟨(S.erase q).powerset.image f,?_,?_⟩
  · have inj : Set.InjOn f ↑(S.erase q).powerset := by
      intro U hu V hv h
      exact (recover hu).symm.trans ((congrArg (fun v : ℕ => v.primeFactors.erase q) h).trans
        (recover hv))
    rw [card_image_iff.mpr inj,card_powerset,card_erase_of_mem mem]
  · intro d hd
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨sub,rem,lt⟩ := select_spec mem ok (mem_powerset.mp hu)
    exact ⟨lt,rem,prod_dvd_prod_of_subset _ _ (fun i => i) sub⟩

/-- One congruence modulo the product supplies exponentially many
linked solution pairs, with all denominators globally distinct. -/
theorem many_pairs {B p q : ℕ} {S : Finset ℕ} (hp : p.Prime) (one : p%24 = 1)
    (mem : q ∈ S) (ok : ∀ r ∈ S, r.Prime ∧ r%24 = 23 ∧ 4*B < r)
    (sm : 4*(∏ a ∈ S, a)^2 < p) (pin : (∏ a ∈ S, a) ∣ 3*p+2) :
    HasPairs p B (2^(S.card-1)) := by
  obtain ⟨G,card,good⟩ := many_divisors mem ok
  let ds := G.orderEmbOfFin card
  have pos := Finset.prod_pos (s := S) (f := fun r => r)
    (fun r hr => (ok r hr).1.pos)
  have valid (i : Fin (2^(S.card-1))) :
      4*B < ds i ∧ ds i ≤ ∏ a ∈ S, a ∧ ds i%24 = 23 ∧ ds i ∣ 3*p+2 := by
    obtain ⟨lo,rem,dv⟩ := good _ (G.orderEmbOfFin_mem card i)
    exact ⟨lo,Nat.le_of_dvd pos dv,rem,dvd_trans dv pin⟩
  obtain ⟨T,pairs,count⟩ := pairs_of_divisors hp one sm ds ds.strictMono valid
  exact ⟨T,fun i => (pairs i).fractions hp.pos,count⟩

end ErdosStraus.Joint
