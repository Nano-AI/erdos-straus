module

public import ErdosStraus.GcdOrder
public import ErdosStraus.GcdResidue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
Control reuse of entries. The forbidden values can be chosen after p,
and the same supply serves every forbidden set of the prescribed size.
-/
public section
namespace ErdosStraus.GcdProfile
open Finset Tower

variable {p g a u D : ℕ} {v : Bool} {W : Finset ℕ}

@[expose] def Available (p g a u : ℕ) (v : Bool) (F : Finset ℕ) : Prop :=
  ∃ b c, Data p (left p v) (right p v) g a b c ∧ b ≡ u [MOD a] ∧
    a < b ∧ b < c ∧ ∀ i, (core g a b c).entry i ∉ F

@[expose] def Rich (p g a u : ℕ) (v : Bool) (D : ℕ) : Prop :=
  ∀ F : Finset ℕ, F.card ≤ D → Available p g a u v F

theorem Available.allowed {F : Finset ℕ} (h : Available p g a u v F) (hm : p%4 = 1) :
    Allowed p g v := by
  obtain ⟨_,_,r,_⟩ := h
  exact r.allowed hm

private theorem avoid (R : ℕ → Row)
    (inj : ∀ i, Set.InjOn (fun q => (R q).entry i) (W : Set ℕ))
    (size : 3*D < W.card) (F : Finset ℕ) (le : F.card ≤ D) :
    ∃ q ∈ W, ∀ i, (R q).entry i ∉ F := by
  let bad (i : Column) := W.filter fun q => (R q).entry i ∈ F
  have bound (i : Column) : (bad i).card ≤ D := by
    apply le_trans _ le
    exact card_le_card_of_injOn (fun q => (R q).entry i) (fun _ h => (mem_filter.mp h).2)
      (fun x hx y hy => inj i (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  by_contra! failed
  have cover : W ⊆ bad .a ∪ bad .b ∪ bad .c := by
    intro q hq
    obtain ⟨i,hi⟩ := failed q hq
    have h : q ∈ bad i := mem_filter.mpr ⟨hq,hi⟩
    cases i
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have s := card_le_card cover
  have t := card_union_le (bad .a ∪ bad .b) (bad .c)
  have u := card_union_le (bad .a) (bad .b)
  have := bound .a
  have := bound .b
  have := bound .c
  omega

theorem rich_of_tests (hp : p.Prime) (pg : 0 < g) (pa : 0 < a) (co : u.Coprime a)
    (big : 4*g*a*a < p) (size : 3*D < W.card)
    (ok : ∀ q ∈ W, Test (left p v) (right p v) g a u q ∧ 4*g*a*a < q ∧ q^2 < p) :
    Rich p g a u v D := by
  have unit : (right p v).Coprime (4*g*a) := by
    cases v
    · have lt := (Nat.le_mul_of_pos_right _ pa).trans_lt big
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) lt)
    · exact Nat.coprime_one_left _
  have rows (q : ℕ) (hq : q ∈ W) := (ok q hq).1.recover hp (weights p v) pg pa co unit
  choose! b c data rem eq using rows
  have tri (q : ℕ) (hq : q ∈ W) := (data q hq).triangular (eq q hq)
    (ok q hq).2.1 (ok q hq).2.2
  let R q := core g a (b q) (c q)
  have inj (i : Column) : Set.InjOn (fun q => (R q).entry i) (W : Set ℕ) :=
    fun q hq q' hq' => column hp.pos (data q hq) (eq q hq) (tri q hq).2
      (data q' hq') (eq q' hq') (tri q' hq').2 i
  intro F le
  obtain ⟨q,hq,hit⟩ := avoid R inj size F le
  exact ⟨b q,c q,data q hq,rem q hq,(tri q hq).1,(tri q hq).2,hit⟩

end ErdosStraus.GcdProfile
