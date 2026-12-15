module

public import ErdosStraus.PowerSubsets
public import ErdosStraus.PowerTheorem
public import Mathlib.Data.Nat.Log

/-!
A finite, integer-only version of the asymptotic lower bound.
The cofactor after removing B^n is arbitrary. No upper bound on the
target denominator and no primality or coprimality hypotheses are needed.
-/
public section
namespace ErdosStraus.Powers
variable {B m a n k : ℕ}

theorem subset_threshold (hb : 1 < B) (hm : 0 < m) :
    ∃ T : ℕ, 0 < T ∧ ∀ a k : ℕ, 2 ≤ a → (k+1)*a ≤ 2^a →
      ∀ n : ℕ, T*2^((k+2)*a) ≤ n →
        ∀ N : ℕ, 0 < N → B^n ∣ N → Pack B m N (2^(2^k+1-m)) := by
  obtain ⟨T,ht,all⟩ := index_threshold_multiples hb hm
  refine ⟨T*5,by positivity,?_⟩
  intro a k ha hk n hn
  obtain ⟨M,odd,le,S,sz,idx⟩ := many_indices ha hk
  rw [mul_assoc] at hn
  rw [← sz]
  exact all n M odd ((Nat.mul_le_mul_left T le).trans hn) S idx

/-- The number of independent prime choices whose subproducts we use. -/
@[expose] def subsetDimension (n : ℕ) : ℕ :=
  Nat.log 2 n / (Nat.log 2 (Nat.log 2 n) + 1) - 3

private theorem three_rows {u : ℕ} (h : 16 ≤ u) :
    3*(Nat.log 2 u+1) ≤ u := by
  have f (l : ℕ) (hl : 4 ≤ l) : 3*(l+1) ≤ 2^l := by
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ l hl ih => rw [pow_succ]; omega
  have b := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^4 ≤ u from h)
  exact (f _ b).trans (Nat.pow_log_le_self _ (by omega))

theorem dimension_bounds {T : ℕ} (h : 2^(T+16) ≤ n) :
    ∃ a : ℕ, 2 ≤ a ∧ (subsetDimension n+1)*a ≤ 2^a ∧
      T*2^((subsetDimension n+2)*a) ≤ n := by
  let u := Nat.log 2 n
  let a := Nat.log 2 u+1
  let k := subsetDimension n
  have two : 1 < (2 : ℕ) := by decide
  have big : T+16 ≤ u := Nat.le_log_of_pow_le two h
  have ha : 2 ≤ a := Nat.succ_le_succ (Nat.log_pos two (by omega : 2 ≤ u))
  have le : 3 ≤ u/a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
    (three_rows (by omega : 16 ≤ u))
  have room : (k+3)*a ≤ u := by
    have eq : k+3 = u/a := Nat.sub_add_cancel le
    rw [eq]
    exact Nat.div_mul_le_self _ _
  have high : u ≤ 2^a := (Nat.lt_pow_succ_log_self two u).le
  refine ⟨a,ha,?_,?_⟩
  · exact (Nat.mul_le_mul_right a (by omega : k+1 ≤ k+3)).trans (room.trans high)
  have nz : n ≠ 0 := (lt_of_lt_of_le (by positivity) h).ne'
  calc
    _ ≤ 2^a * 2^((k+2)*a) := Nat.mul_le_mul_right _ (show T ≤ 2^a by omega)
    _ = 2^((k+3)*a) := by rw [← pow_add,show a+(k+2)*a=(k+3)*a by ring]
    _ ≤ 2^u := Nat.pow_le_pow_right (by decide) room
    _ ≤ n := Nat.pow_log_le_self _ nz

/-- For every fixed positive m and base B > 1, and all sufficiently large
n, every positive multiple N of B^n has this many three-term representations
of m/N with distinct denominators throughout and first term prime to B. -/
theorem many_at_multiples (hb : 1 < B) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ N : ℕ, 0 < N → B^n ∣ N → Pack B m N (2^(2^(subsetDimension n)+1-m)) := by
  obtain ⟨T,_,all⟩ := subset_threshold hb hm
  refine ⟨2^(T+16),?_⟩
  intro n h
  obtain ⟨a,ha,hk,room⟩ := dimension_bounds h
  exact all a _ ha hk n room

end ErdosStraus.Powers
