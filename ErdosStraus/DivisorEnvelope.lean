module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A uniform, explicit version of the elementary divisor bound. We keep all
estimates in natural numbers. For each positive k the k-th power of the
divisor function at n is at most a constant depending only on k times n.
The same estimate holds for its maximum up to n.
-/
public section
namespace ErdosStraus.Pointwise
open Finset

def envelope (N : ℕ) : ℕ := (range (N+1)).sup fun t => t.divisors.card

theorem divisors_le_envelope {x N : ℕ} (hx : x ≤ N) :
    x.divisors.card ≤ envelope N :=
  le_sup (f := fun t : ℕ => t.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le hx))

theorem log_le_envelope {x N : ℕ} (hx : 0 < x) (h : x ≤ N) :
    Nat.log 2 x + 1 ≤ envelope N := by
  have b := divisors_le_envelope ((Nat.pow_log_le_self 2 hx.ne').trans h)
  rwa [Nat.divisors_prime_pow Nat.prime_two,card_map,card_range] at b

private theorem smallPrime {k p : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^k ≤ k^k*p^e := by
  have hh : e+1 ≤ k*(e/k+1) := (Nat.div_lt_iff_lt_mul hk).mp
    (Nat.lt_succ_self (e/k)) |>.trans_eq (mul_comm _ _)
  have h : e+1 ≤ k*2^(e/k) :=
    hh.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := e/k)))
  calc
    _ ≤ (k*2^(e/k))^k := Nat.pow_le_pow_left h _
    _ = k^k*2^(k*(e/k)) := by rw [mul_pow,← pow_mul,mul_comm (e/k)]
    _ ≤ k^k*2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le e k))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e)

private theorem largePrime {k p : ℕ} (hp : 2^k ≤ p) (e : ℕ) :
    (e+1)^k ≤ p^e := by
  calc
    _ ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
    _ = (2^k)^e := by rw [← pow_mul,← pow_mul,mul_comm e k]
    _ ≤ _ := Nat.pow_le_pow_left hp _

theorem divisors_pow_le {k : ℕ} (hk : 0 < k) (n : ℕ) :
    n.divisors.card^k ≤ (k^k)^(2^k)*n := by
  by_cases hn : n = 0
  · simp [hn,hk.ne']
  let L := n.primeFactors.filter (fun p => p < 2^k)
  let H := n.primeFactors.filter (fun p => ¬p < 2^k)
  have ha : L.card ≤ 2^k := by
    rw [← card_range (2^k)]
    exact card_le_card (show L ⊆ range (2^k) from fun p h => mem_range.mpr (mem_filter.mp h).2)
  have hL : (∏ p ∈ L, (n.factorization p + 1)^k) ≤
      (k^k)^(2^k) * ∏ p ∈ L, p^(n.factorization p) := by
    calc
      _ ≤ ∏ p ∈ L, k^k*p^(n.factorization p) := by
        apply prod_le_prod
        exact fun p h => smallPrime hk
          (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).two_le _
      _ = (k^k)^L.card * ∏ p ∈ L, p^(n.factorization p) := by
        rw [prod_mul_distrib,prod_const]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) ha)
  have hH : (∏ p ∈ H, (n.factorization p + 1)^k) ≤ ∏ p ∈ H, p^(n.factorization p) :=
    prod_le_prod fun _ h => largePrime (le_of_not_gt (mem_filter.mp h).2) _
  rw [Nat.card_divisors hn,← prod_pow,
    ← prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < 2^k)]
  refine (Nat.mul_le_mul hL hH).trans_eq ?_
  rw [mul_assoc]
  exact congrArg ((k^k)^(2^k) * ·) ((prod_filter_mul_prod_filter_not n.primeFactors
    (fun p => p < 2^k) (fun p => p^(n.factorization p))).trans
    (Nat.prod_primeFactors_pow_factorization hn).symm)

theorem envelope_pow_le {k : ℕ} (hk : 0 < k) (N : ℕ) :
    envelope N ^ k ≤ (k^k)^(2^k)*N := by
  obtain ⟨t,ht,e⟩ := sup_mem_of_nonempty (f := fun t : ℕ => t.divisors.card)
    (show (range (N+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  unfold envelope
  rw [← e]
  exact (divisors_pow_le hk t).trans (Nat.mul_le_mul_left _
    (Nat.le_of_lt_succ (mem_range.mp ht)))

/-- The position of a divisor in a fixed enumeration. -/
noncomputable def rank (N a : ℕ) : ℕ :=
  if h : a ∈ N.divisors then (N.divisors.equivFin ⟨a,h⟩).val else 0

theorem rank_lt {N a M : ℕ} (h : a ∣ N) (hN : 0 < N) (hM : N ≤ M) :
    rank N a < envelope M := by
  rw [rank,dite_eq_left (Nat.mem_divisors.mpr ⟨h,hN.ne'⟩)]
  exact lt_of_lt_of_le (Fin.isLt _) (divisors_le_envelope hM)

theorem rank_inj {N a b : ℕ} (ha : a ∣ N) (hb : b ∣ N) (hn : 0 < N)
    (e : rank N a = rank N b) : a = b := by
  rw [rank,rank,dite_eq_left (Nat.mem_divisors.mpr ⟨ha,hn.ne'⟩),
    dite_eq_left (Nat.mem_divisors.mpr ⟨hb,hn.ne'⟩)] at e
  exact congrArg Subtype.val (N.divisors.equivFin.injective (Fin.ext e))

end ErdosStraus.Pointwise
