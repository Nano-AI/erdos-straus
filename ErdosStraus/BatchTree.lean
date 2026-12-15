module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Selective divisibility queries. At a node whose leaves all have the
common divisor w, the composite test wr for a new prime r not dividing w
is an exact OR over the leaves. No coprimality between rows is assumed. -/
public section
namespace ErdosStraus.Batch

/-- A row keeps its identity even if two numerical values coincide.
Only candidates up to the given bound are wanted. -/
structure Row where
  id : ℕ
  bound : ℕ
  value : ℕ
  deriving DecidableEq

inductive Tree where
  | leaf (row : Row)
  | fork (left right : Tree)

namespace Tree

@[expose] def rows : Tree → List Row
  | .leaf x => [x]
  | .fork a b => a.rows ++ b.rows

@[expose] def weight : Tree → ℕ
  | .leaf x => x.value
  | .fork a b => a.weight * b.weight

@[expose] def low : Tree → ℕ
  | .leaf x => x.bound
  | .fork a b => min a.low b.low

@[expose] def high : Tree → ℕ
  | .leaf x => x.bound
  | .fork a b => max a.high b.high

theorem bounds {t : Tree} {x : Row} (h : x ∈ t.rows) : t.low ≤ x.bound ∧ x.bound ≤ t.high := by
  induction t with
  | leaf a =>
    simp only [rows,List.mem_singleton] at h
    subst x
    exact ⟨le_rfl,le_rfl⟩
  | fork a b ia ib =>
    simp only [rows,List.mem_append] at h
    simp only [low,high]
    rcases h with h|h
    · have := ia h; omega
    · have := ib h; omega

theorem prod_eq (t : Tree) : t.weight = (t.rows.map Row.value).prod := by
  induction t <;> simp_all [rows,weight]

theorem common_factor {t : Tree} {w : ℕ} (h : ∀ x ∈ t.rows, w ∣ x.value) :
    w ∣ t.weight := by
  induction t with
  | leaf x => exact h x (by simp [rows])
  | fork a b ia _ =>
    exact Nat.dvd_mul_right_of_dvd (ia (fun x hx => h x (by simp [rows,hx]))) _

/-- The product test is exact for an extension by a prime new to w.
The first pass is the special case w = 1. -/
theorem node_iff {t : Tree} {w r : ℕ} (pr : r.Prime) (new : ¬r ∣ w)
    (h : ∀ x ∈ t.rows, w ∣ x.value) :
    w*r ∣ t.weight ↔ ∃ x ∈ t.rows, w*r ∣ x.value := by
  have reduce {n : ℕ} (hw : w ∣ n) : w*r ∣ n ↔ r ∣ n :=
    ⟨dvd_trans (dvd_mul_left r w),
      fun hr => (pr.coprime_iff_not_dvd.mpr new).symm.mul_dvd_of_dvd_of_dvd hw hr⟩
  induction t with
  | leaf a => simp [rows,weight]
  | fork a b ia ib =>
    have h₁ : ∀ x ∈ a.rows, w ∣ x.value := fun _ hx => h _ (by simp [rows,hx])
    have h₂ : ∀ x ∈ b.rows, w ∣ x.value := fun _ hx => h _ (by simp [rows,hx])
    rw [reduce (common_factor h),weight,pr.dvd_mul,← reduce (common_factor h₁),
      ← reduce (common_factor h₂)]
    refine Iff.trans (or_congr (ia h₁) (ib h₂)) ?_
    simp only [rows,List.mem_append,or_and_right,exists_or]

/-- Candidate-specific traversal. Tests at one node for different
candidates can be performed by a single remainder tree. Repeated prime
extensions are tested only at leaves. -/
@[expose] def route (w r : ℕ) : Tree → List Row
  | .leaf x => if w*r ≤ x.bound ∧ w*r ∣ x.value then [x] else []
  | .fork a b =>
    let t := fork a b
    if t.high < w*r then []
    else if w*r ≤ t.low ∧ ¬r ∣ w ∧ ¬w*r ∣ t.weight then []
    else route w r a ++ route w r b

theorem route_eq {t : Tree} {w r : ℕ} (pr : r.Prime)
    (h : ∀ x ∈ t.rows, w ∣ x.value) :
    t.route w r = t.rows.filter (fun x => decide (w*r ≤ x.bound ∧ w*r ∣ x.value)) := by
  induction t with
  | leaf x =>
    rw [rows,route,List.filter_cons]
    simp only [List.filter_nil,decide_eq_true_eq]
  | fork a b ia ib =>
    have h₁ : ∀ x ∈ a.rows, w ∣ x.value := fun _ hx => h _ (by simp [rows,hx])
    have h₂ : ∀ x ∈ b.rows, w ∣ x.value := fun _ hx => h _ (by simp [rows,hx])
    rw [route]
    split
    · rename_i big
      symm
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have := (bounds hx).2
      simp [show ¬ w*r ≤ x.bound by omega]
    split
    · rename_i miss
      symm
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have bad : ¬w*r ∣ x.value := fun d =>
        miss.2.2 ((node_iff pr miss.2.1 h).mpr ⟨x,hx,d⟩)
      simp [bad]
    · rw [ia h₁,ib h₂,rows,List.filter_append]

end Tree

/-- The only generated states are actual divisors congruent to 3 mod 4.
The pair rule draws its two primes from the root list, with repetition. -/
inductive Generated (H B : ℕ) : ℕ → Prop
  | root {r : ℕ} (pr : r.Prime) (rem : r%4 = 3) (small : r ≤ B) (dv : r ∣ H) :
      Generated H B r
  | extend {w r : ℕ} (prev : Generated H B w) (pr : r.Prime) (rem : r%4 = 1)
      (small : w*r ≤ B) (dv : w*r ∣ H) : Generated H B (w*r)
  | pair {w r t : ℕ} (prev : Generated H B w)
      (pr : r.Prime) (mr : r%4 = 3) (sr : r ≤ B) (dr : r ∣ H)
      (pt : t.Prime) (mt : t%4 = 3) (st : t ≤ B) (dt : t ∣ H)
      (small : w*r*t ≤ B) (dv : w*r*t ∣ H) : Generated H B (w*r*t)

theorem Generated.spec {H B q : ℕ} (h : Generated H B q) :
    q%4 = 3 ∧ q ≤ B ∧ q ∣ H := by
  induction h with
  | root _ rem small dv => exact ⟨rem,small,dv⟩
  | extend _ _ rem small dv ih =>
    exact ⟨by rw [Nat.mul_mod,ih.1,rem],small,dv⟩
  | @pair w r t _ _ mr _ _ _ mt _ _ small dv ih =>
    exact ⟨by rw [Nat.mul_mod (w*r) t, Nat.mul_mod w r, ih.1,mr,mt],small,dv⟩

private theorem residues {a b : ℕ} (h : (a*b)%4 = 3) :
    a%4 = 1 ∧ b%4 = 3 ∨ a%4 = 3 ∧ b%4 = 1 := by
  rw [Nat.mul_mod] at h
  rcases (show a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 by omega) with e|e|e|e <;>
    rw [e] at h <;> omega

/-- No prime factorization of H is an input to the generation rules.
Induction on the desired divisor proves that none are missed. -/
theorem generated_iff {H B q : ℕ} :
    Generated H B q ↔ q%4 = 3 ∧ q ≤ B ∧ q ∣ H := by
  refine ⟨Generated.spec,?_⟩
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rintro ⟨rem,le,dv⟩
    obtain ⟨r,pr,b,eq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hb : 0 < b := by by_contra! h; rw [show b = 0 by omega,mul_zero] at eq; omega
    have br : b < q := by
      rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt hb
    by_cases one : b = 1
    · rw [one,mul_one] at eq
      exact .root (eq.symm ▸ pr) rem le dv
    rw [eq] at rem
    rcases residues rem with ⟨mr,mb⟩ | ⟨mr,mb⟩
    · rw [eq,mul_comm] at le dv ⊢
      exact .extend (ih b br ⟨mb,(Nat.le_mul_of_pos_right b pr.pos).trans le,
        dvd_trans (dvd_mul_right _ _) dv⟩) pr mr le dv
    obtain ⟨t,pt,c,eb⟩ := Nat.exists_prime_and_dvd one
    have hc : 0 < c := Nat.pos_of_mul_pos_left (eb ▸ hb : 0 < t*c)
    have eq' : q = c*r*t := by rw [eq,eb]; ac_rfl
    have cr : c*r < q := by
      rw [eq']; simpa using Nat.mul_lt_mul_of_pos_left pt.one_lt (Nat.mul_pos hc pr.pos)
    have csmall : c ≤ c*r := Nat.le_mul_of_pos_right _ pr.pos
    have rc : r ≤ c*r := Nat.le_mul_of_pos_left _ hc
    have dcr : c*r ∣ q := ⟨t,eq'⟩
    have d' := dvd_trans dcr dv
    have test := residues (show (c*r*t)%4 = 3 by rwa [← eq',eq])
    rcases test with ⟨mcr,mt⟩|⟨mcr,mt⟩
    · have mc : c%4 = 3 := by
        rw [Nat.mul_mod,mr] at mcr
        omega
      have lt : t ≤ q := by rw [eq']; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hc pr.pos)
      have dt : t ∣ H := dvd_trans (show t ∣ q by rw [eq']; exact dvd_mul_left _ _) dv
      have dc := dvd_trans (dvd_mul_right c r) d'
      have dr := dvd_trans (dvd_mul_left r c) d'
      have prev := ih c (by omega) ⟨mc,by omega,dc⟩
      rw [eq'] at dv le ⊢
      exact .pair prev pr mr (by omega) dr pt mt (by omega) dt le dv
    · have prev := ih (c*r) cr ⟨mcr,by omega,d'⟩
      rw [eq'] at dv le ⊢
      exact .extend prev pt mt le dv

end ErdosStraus.Batch
