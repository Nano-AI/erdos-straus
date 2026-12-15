module

public import ErdosStraus.MixedLocal
import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ChineseRemainder

/-!
Choose as many independent mixed products as desired, avoiding all
small prime factors and any fixed modulus M. The prescribed choices
of success and failure will be made *after* fixing these products.
-/
public section
namespace ErdosStraus.Mixed.Seed
open Finset
open scoped Function
variable {M B K x y : ℕ} {S : Finset ℕ}

structure Family (M B : ℕ) (S : Finset ℕ) : Prop where
  mod_dvd : ∀ x ∈ S, M ∣ a x
  seven : ∀ x ∈ S, 7 ∣ a x
  rough : ∀ x ∈ S, ∀ q : ℕ, q.Prime → q ∣ t x → B < q
  high : ∀ x ∈ S, B < t x
  independent : Set.Pairwise (S : Set ℕ) (Nat.Coprime on t)
  distinct_h : Set.InjOn h (S : Set ℕ)
  distinct_k : Set.InjOn k (S : Set ℕ)

theorem exists_family (M B K : ℕ) (pm : 0 < M) :
    ∃ S : Finset ℕ, S.card = K ∧ Family M B S := by
  induction K with
  | zero =>
    refine ⟨∅,card_empty,?_⟩
    constructor <;> simp
  | succ K ih =>
    obtain ⟨S,card,f⟩ := ih
    let N := M+B+S.sup (fun x => t x+k x)+8
    let x := Nat.factorial N-2
    have eq : a x = Nat.factorial N := by
      have := Nat.self_le_factorial N
      unfold x a
      unfold N at *
      omega
    have above : N ≤ a x := by rw [eq]; exact Nat.self_le_factorial _
    have div {d : ℕ} (pd : 0 < d) (le : d ≤ N) : d ∣ a x := by
      rw [eq]; exact Nat.dvd_factorial pd le
    have sep (y : ℕ) (hy : y ∈ S) : t y+k y < N := by
      have e : t y+k y ≤ S.sup (fun z => t z+k z) := le_sup (f := fun z => t z+k z) hy
      unfold N; omega
    have nx : x ∉ S := by
      intro hx
      have := sep x hx
      have := pt x
      omega
    have dis (y : ℕ) (hy : y ∈ S) : (t y).Coprime (t x) := by
      have v := sep y hy
      exact (a_t x).of_dvd_left (div (Nat.zero_lt_of_lt (pt y)) (by omega))
    have extra : ∀ q : ℕ, q.Prime → q ∣ t x → B < q := by
      intro q hq dq
      by_contra! small
      have g := Nat.dvd_gcd (div hq.pos (by unfold N; omega)) dq
      rw [(a_t x).gcd_eq_one] at g
      exact hq.ne_one (Nat.eq_one_of_dvd_one g)
    refine ⟨insert x S,by rw [card_insert_of_notMem nx,card],?_⟩
    have grow (u : ℕ → ℕ) (h₁ : a x < u x) (h₂ : ∀ z, u z ≤ k z)
        (inj : Set.InjOn u (S : Set ℕ)) : Set.InjOn u (↑(insert x S) : Set ℕ) := by
      have lt (y : ℕ) (hy : y ∈ S) : u y < u x := by
        have := sep y hy
        have := h₂ y
        omega
      intro y hy z hz he
      rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
      · rfl
      · exact ((lt z hz).ne he.symm).elim
      · exact ((lt y hy).ne he).elim
      · exact inj hy hz he
    refine ⟨?_,?_,?_,?_,?_,grow h (ph x) (fun z => (right_larger z).le) f.distinct_h,
      grow k (pk x) (fun _ => le_rfl) f.distinct_k⟩
    · rw [forall_mem_insert]
      exact ⟨div pm (by unfold N; omega),f.mod_dvd⟩
    · rw [forall_mem_insert]
      exact ⟨div (by decide) (by unfold N; omega),f.seven⟩
    · rw [forall_mem_insert]
      exact ⟨extra,f.rough⟩
    · rw [forall_mem_insert]
      exact ⟨lt_trans (lt_of_lt_of_le (by unfold N; omega) above) (pt x),
        f.high⟩
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
    · exact (ne rfl).elim
    · exact (dis _ hz).symm
    · exact dis _ hy
    · exact f.independent hy hz ne

theorem Family.even (f : Family M B S) (four : 4 ∣ M) (hx : x ∈ S) : 2 ∣ a x :=
  dvd_trans (by decide : 2 ∣ 4) (dvd_trans four (f.mod_dvd x hx))

theorem Family.distinct (f : Family M B S) : Set.InjOn t (S : Set ℕ) := by
  intro x hx y hy e
  by_contra bad
  have co := f.independent hx hy bad
  change (t x).Coprime (t y) at co
  rw [e,Nat.coprime_self] at co
  have := (pa y).trans (pt y)
  omega

theorem Family.free (f : Family M B S) : M.Coprime (∏ x ∈ S, t x) :=
  Nat.coprime_prod_right_iff.mpr fun x hx => (a_t x).of_dvd_left (f.mod_dvd x hx)

end ErdosStraus.Mixed.Seed
