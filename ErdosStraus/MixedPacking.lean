module

public import ErdosStraus.MixedChoice
import Mathlib.Tactic.Choose

/-!
One representation at each active position, with no repetitions among
the parts prime to p, even inside one triple. The same list of products
and the same cutoff work for every prescription.
-/
public section
namespace ErdosStraus.Mixed.Seed
open Finset

@[expose] def On (U V : Finset ℕ) (n : ℕ) (v : Bool) : Prop :=
  if v then n ∈ U else n ∈ V

structure Packing (p : ℕ) (T U V : Finset ℕ) (R : ℕ → Bool → Tower.Row) : Prop where
  represented : ∀ n ∈ T, ∀ v, On U V n v → Realizes p n v (R n v)
  separate : ∀ n ∈ T, ∀ m ∈ T, ∀ v w, On U V n v → On U V m w →
    ∀ i j, (R n v).entry i = (R m w).entry j → n = m ∧ v = w ∧ i = j

variable {p M w B : ℕ} {S : Finset ℕ} {Q : ℕ → ℕ}

theorem Labelled.packing (f : Labelled M B S Q) (four : 4 ∣ M)
    (unit : w.Coprime M) (rw4 : w ≡ 1 [MOD 4]) (U V : Finset ℕ) :
    ∃ C : ℕ, C.Coprime (modulus M S) ∧ ∀ p : ℕ, p ≡ C [MOD modulus M S] →
      p ≡ w [MOD M] ∧ Pattern p (S.image t) U V ∧
      (p.Prime → (S.sup t+1)^4 < p → ∃ R, Packing p (S.image t) U V R) := by
  let u (n : ℕ) := decide (n ∈ U)
  let v (n : ℕ) := decide (n ∈ V)
  obtain ⟨C,unitC,cl⟩ := f.crt four unit rw4 u v
  refine ⟨C,unitC,fun p hp => ?_⟩
  obtain ⟨rwM,requests⟩ := cl p hp
  refine ⟨rwM,?_,?_⟩
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    have ⟨co,hit⟩ := requests x hx
    exact ⟨co,by simpa [u,v] using hit.exact (f.solo x hx) (f.even four hx)⟩
  intro prime large
  have idx (n : ℕ) (hn : n ∈ S.image t) : ∃ x ∈ S, t x = n := mem_image.mp hn
  choose! I mem eq using idx
  let d (n : ℕ) (b : Bool) := select (I n) (Q (I n)) b (u n && v n)
  have pick (n : ℕ) (hn : n ∈ S.image t) (b : Bool) (hb : On U V n b) :
      (d n b).Active p n b := by
    have hi := mem n hn
    have hit := (requests (I n) hi).2
    have enabled : (if b then u (t (I n)) else v (t (I n))) = true := by
      cases b <;> simpa [On,u,v,eq n hn] using hb
    have s := hit.active (f.solo _ hi) (f.even four hi) enabled
    rw [eq n hn] at s
    exact s
  have bound (n : ℕ) (hn : n ∈ S.image t) : n ≤ S.sup t :=
    (eq n hn) ▸ (le_sup (f := t) (mem n hn))
  refine ⟨fun n b => (d n b).row p b,fun n hn b hb =>
    Atom.realized prime (pick n hn b hb) (bound n hn) large,?_⟩
  intro n hn m hm b c hb hc i j same
  obtain ⟨rfl,he⟩ := Atom.separate (pick n hn b hb) (pick m hm c hc)
    (bound n hn) (bound m hm) large same
  have e := f.recover (mem n hn) (mem m hm) he
  have nm : n = m := (eq n hn).symm.trans ((congrArg t e).trans (eq m hm))
  subst m
  exact ⟨rfl,rfl,Atom.column_unique (pick n hn b hb) same⟩

/-- One reduced subprogression per prescription. For all sufficiently
large primes in it the chosen solutions use disjoint p-free parts. -/
theorem packed_patterns (pm : 0 < M) (four : 4 ∣ M) (unit : w.Coprime M)
    (rw4 : w ≡ 1 [MOD 4]) (B K : ℕ) :
    ∃ (T : Finset ℕ) (P H : ℕ), Products M B K T ∧ 0 < P ∧
      ∀ U V : Finset ℕ, ∃ C : ℕ, C.Coprime P ∧
        ∀ p : ℕ, p ≡ C [MOD P] → p ≡ w [MOD M] ∧ Pattern p T U V ∧
          (p.Prime → H < p → ∃ R, Packing p T U V R) := by
  obtain ⟨S,Q,card,f⟩ := labelled M B K pm
  exact ⟨S.image t,modulus M S,(S.sup t+1)^4,f.products card,modulus_pos pm S,
    f.packing four unit rw4⟩

end ErdosStraus.Mixed.Seed
