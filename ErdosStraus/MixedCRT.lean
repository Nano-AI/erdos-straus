module

public import ErdosStraus.MixedPattern
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Choose

/-!
Four independent choices at each of K pairwise coprime products,
on one fixed list and with one modulus common to all the patterns.
-/
public section
namespace ErdosStraus.Mixed.Seed
open Finset
open scoped Function
variable {M B K x y p w : ℕ} {S : Finset ℕ} {Q : ℕ → ℕ}

structure Labelled (M B : ℕ) (S : Finset ℕ) (Q : ℕ → ℕ) : Prop extends Family M B S where
  solo : ∀ x ∈ S, Solo x (Q x)
  distinct_q : Set.InjOn Q (S : Set ℕ)
  low : ∀ x ∈ S, ∀ y ∈ S, Q x ≤ a y

theorem labelled (M B K : ℕ) (pm : 0 < M) :
    ∃ (S : Finset ℕ) (Q : ℕ → ℕ), S.card = K ∧ Labelled M B S Q := by
  let R := 4*K+4
  obtain ⟨S,card,f⟩ := exists_family (M * Nat.factorial R) B K
    (Nat.mul_pos pm (Nat.factorial_pos _))
  let idx (x : ℕ) := if hx : x ∈ S then (S.equivFin ⟨x,hx⟩).val else 0
  let Q (x : ℕ) := 4*idx x+3
  have bound (x : ℕ) (hx : x ∈ S) : Q x ≤ R := by
    have e : idx x < K := by
      unfold idx
      rw [dite_eq_left hx,← card]
      exact Fin.isLt _
    unfold Q R; omega
  have div (x : ℕ) (hx : x ∈ S) : Nat.factorial R ∣ a x :=
    dvd_trans (dvd_mul_left _ _) (f.mod_dvd x hx)
  have base : Family M B S :=
    { f with mod_dvd := fun x hx => dvd_trans (dvd_mul_right _ _) (f.mod_dvd x hx) }
  refine ⟨S,Q,card,⟨base,?_,?_,?_⟩⟩
  · intro x hx
    have le := bound x hx
    have big : 2 < Q x := by unfold Q; omega
    exact ⟨by unfold Q; omega,dvd_trans (Nat.dvd_factorial (by omega) le) (div x hx),
      dvd_trans (Nat.dvd_factorial (by omega) (by omega)) (div x hx)⟩
  · intro x hx y hy he
    change x ∈ S at hx
    change y ∈ S at hy
    have e : idx x = idx y := by unfold Q at he; omega
    unfold idx at e
    rw [dite_eq_left hx,dite_eq_left hy] at e
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext e))
  · intro x hx y hy
    exact (bound x hx).trans ((Nat.self_le_factorial R).trans
      (Nat.le_of_dvd (Nat.zero_lt_of_lt (pa y)) (div y hy)))

@[expose] def modulus (M : ℕ) (S : Finset ℕ) := M * ∏ x ∈ S, t x

theorem modulus_pos (pm : 0 < M) (S : Finset ℕ) : 0 < modulus M S :=
  Nat.mul_pos pm (prod_pos fun x _ => Nat.zero_lt_of_lt (pt x))

theorem Labelled.crt (f : Labelled M B S Q) (four : 4 ∣ M)
    (unit : w.Coprime M) (rw4 : w ≡ 1 [MOD 4]) (U V : ℕ → Bool) :
    ∃ C : ℕ, C.Coprime (modulus M S) ∧ ∀ p : ℕ, p ≡ C [MOD modulus M S] →
      p ≡ w [MOD M] ∧ ∀ x ∈ S, (p+1).Coprime (t x) ∧
        Request x (Q x) p (U (t x)) (V (t x)) := by
  have local_hit (x : ℕ) (hx : x ∈ S) :=
    local_class (f.solo x hx) (f.even four hx) (f.seven x hx) (U (t x)) (V (t x))
  choose! c hc H using local_hit
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset c t S
    (fun x _ => (Nat.zero_lt_of_lt (pt x)).ne') f.independent
  obtain ⟨C,r,e⟩ := Nat.chineseRemainder f.free w z
  have rc (x : ℕ) (hx : x ∈ S) : C ≡ c x [MOD t x] :=
    (e.of_dvd (dvd_prod_of_mem t hx)).trans (hz x hx)
  refine ⟨C,?_,?_⟩
  · apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,r.gcd_eq]; exact unit
    apply Nat.coprime_prod_right_iff.mpr
    intro x hx
    rw [Nat.coprime_iff_gcd_eq_one,(rc x hx).gcd_eq]; exact hc x hx
  · intro p s
    have rp := (s.of_dvd (dvd_mul_right _ _)).trans r
    refine ⟨rp,fun x hx => H x hx p ((rp.of_dvd four).trans rw4) ?_⟩
    exact (s.of_dvd (dvd_mul_of_dvd_right (dvd_prod_of_mem t hx) _)).trans (rc x hx)

structure Products (M B K : ℕ) (T : Finset ℕ) : Prop where
  card : T.card = K
  high : ∀ t ∈ T, B < t
  rough : ∀ t ∈ T, ∀ r : ℕ, r.Prime → r ∣ t → B < r
  free : ∀ t ∈ T, M.Coprime t
  independent : Set.Pairwise (T : Set ℕ) Nat.Coprime

theorem Family.products (f : Family M B S) (card : S.card = K) :
    Products M B K (S.image t) := by
  refine ⟨(card_image_iff.mpr f.distinct).trans card,?_,?_,?_,?_⟩
  · intro n hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp hn; exact f.high x hx
  · intro n hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp hn; exact f.rough x hx
  · intro n hn; obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact (a_t x).of_dvd_left (f.mod_dvd x hx)
  · intro m hm n hn ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    exact f.independent hx hy (fun e => ne (congrArg t e))

@[expose] def Pattern (p : ℕ) (T U V : Finset ℕ) : Prop :=
  ∀ n ∈ T, (p+1).Coprime n ∧ (Two p n ↔ n ∈ U) ∧ (One p n ↔ n ∈ V)

theorem Labelled.pattern (f : Labelled M B S Q) (four : 4 ∣ M)
    (unit : w.Coprime M) (rw4 : w ≡ 1 [MOD 4]) (U V : Finset ℕ) :
    ∃ C : ℕ, C.Coprime (modulus M S) ∧ ∀ p : ℕ, p ≡ C [MOD modulus M S] →
      p ≡ w [MOD M] ∧ Pattern p (S.image t) U V := by
  obtain ⟨C,cp,h⟩ := f.crt four unit rw4 (fun n => decide (n ∈ U)) (fun n => decide (n ∈ V))
  refine ⟨C,cp,fun p hp => ⟨(h p hp).1,?_⟩⟩
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  have ⟨co,hit⟩ := (h p hp).2 x hx
  exact ⟨co,by simpa using hit.exact (f.solo x hx) (f.even four hx)⟩

/-- The list and the common modulus are fixed before any requests. -/
theorem patterns (pm : 0 < M) (four : 4 ∣ M) (unit : w.Coprime M)
    (rw4 : w ≡ 1 [MOD 4]) (B K : ℕ) :
    ∃ (T : Finset ℕ) (P : ℕ), Products M B K T ∧ 0 < P ∧
      ∀ U V : Finset ℕ, ∃ C : ℕ, C.Coprime P ∧
        ∀ p : ℕ, p ≡ C [MOD P] → p ≡ w [MOD M] ∧ Pattern p T U V := by
  obtain ⟨S,Q,card,f⟩ := labelled M B K pm
  exact ⟨S.image t,modulus M S,f.products card,modulus_pos pm S,f.pattern four unit rw4⟩

end ErdosStraus.Mixed.Seed
