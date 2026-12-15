module

public import ErdosStraus.PowerRate
import Mathlib.Tactic.Linarith

/-!
By taking one extra odd prime, we absorb any fixed cost in the exponent
of the count. The estimate 3^a rather than 4^a in the size of the
common multiple leaves enough space for this extra choice.
-/
public section
namespace ErdosStraus.Powers
variable {a t B m : ℕ}

private theorem absorb (le : 3*t ≤ a) : t*3^a ≤ 4^a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  calc
    _ ≤ 2^t * 3^(3*t+r) := Nat.mul_le_mul_right _ t.lt_two_pow_self.le
    _ = (2*3^3)^t * 3^r := by rw [pow_add,pow_mul,mul_pow,mul_assoc]
    _ ≤ (4^3)^t * 4^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul,← pow_add]

private theorem fits {l : ℕ} (h : 6 ≤ l) : (l+1)*(l+1) ≤ 2^l := by
  induction l,h using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ]
    nlinarith

/-- The constant F can be the size of an auxiliary modulus. Both
constants can be chosen before the exponent n is specified. -/
theorem reserve_indices (T F : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ M : ℕ, Odd M ∧ T*M ≤ n ∧
      ∃ S : Finset ℕ, 2^(subsetDimension n)+F ≤ S.card ∧
        ∀ e ∈ S, Index e ∧ e ∣ M := by
  refine ⟨2^(2^(15*T+F+6)),?_⟩
  intro n hn
  let u := Nat.log 2 n
  let a := Nat.log 2 u+1
  let k := subsetDimension n
  have two : 1 < (2 : ℕ) := by decide
  have ub : 2^(15*T+F+6) ≤ u := Nat.le_log_of_pow_le two hn
  have up : 0 < u := lt_of_lt_of_le (by positivity) ub
  have large : 15*T+F+6 ≤ Nat.log 2 u := Nat.le_log_of_pow_le two ub
  have low : 15*T+F+6 ≤ a := by unfold a; omega
  have la : a ≤ u/a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
    ((fits (by omega : 6 ≤ Nat.log 2 u)).trans (Nat.pow_log_le_self _ up.ne'))
  have dim : k+3 = u/a := Nat.sub_add_cancel (by omega : 3 ≤ u/a)
  have room : (k+3)*a ≤ u := by rw [dim]; exact Nat.div_mul_le_self _ _
  have room' : (k+1+1)*a ≤ 2^a :=
    (Nat.mul_le_mul_right a (by omega : k+1+1 ≤ k+3)).trans
      (room.trans (Nat.lt_pow_succ_log_self two u).le)
  obtain ⟨M,ho,size,S,card,all⟩ := many_indices_sharp (by omega) room'
  refine ⟨M,ho,?_,S,?_,all⟩
  · calc
      _ ≤ T*(5*3^a*(2^a)^(k+1)) := Nat.mul_le_mul_left _ size
      _ = (T*5*3^a)*(2^a)^(k+1) := by ring
      _ ≤ 4^a*(2^a)^(k+1) := Nat.mul_le_mul_right _ (absorb (by omega))
      _ = 2^((k+3)*a) := by
        rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_add,
          show 2*a+a*(k+1)=(k+3)*a by ring]
      _ ≤ 2^u := Nat.pow_le_pow_right (by decide) room
      _ ≤ n := Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) hn).ne'
  · change 2^k+F ≤ _
    rw [card,pow_succ]
    have := k.lt_two_pow_self
    omega

/-- The loss to the numerator can be removed from the displayed
count by increasing the threshold for n. -/
theorem uniform_at_multiples (hb : 1 < B) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ N : ℕ, 0 < N → B^n ∣ N → Pack B m N (2^2^(subsetDimension n)) := by
  obtain ⟨T,_,all⟩ := index_threshold_multiples hb hm
  obtain ⟨n₀,bound⟩ := reserve_indices T m
  refine ⟨n₀,?_⟩
  intro n hn N pos div
  obtain ⟨M,ho,size,S,card,idx⟩ := bound n hn
  exact (all n M ho size S idx N pos div).restrict
    (Nat.pow_le_pow_right (by decide) (by omega))

end ErdosStraus.Powers
