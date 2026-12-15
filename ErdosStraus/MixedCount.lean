module

public import ErdosStraus.MixedRecover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A uniform bound on all oriented mixed rows with product at most T.
In conventional asymptotic notation, their number is Oε(T^(2/3+ε)).
The integer-power formulation quantifies over all positive k.
-/
public section
noncomputable section
namespace ErdosStraus.Mixed
open Finset
open Pointwise (height envelope height_power)

@[expose] def rows (T : ℕ) : Set Row := {r | r.t ≤ T}
@[expose] def count (T : ℕ) : ℕ := (rows T).ncard
@[expose] def codes (T : ℕ) : Finset (Bool × Key) := univ ×ˢ keys T

theorem card_codes (T : ℕ) :
    (codes T).card = 2*(limit T+1)*envelope (height T)^4 := by
  simp only [codes,keys,Finset.card_product,Finset.card_univ,Fintype.card_bool,Finset.card_range]
  ring

theorem bound (T : ℕ) : (rows T).Finite ∧
    count T ≤ 2*(limit T+1)*envelope (height T)^4 := by
  have maps : Set.MapsTo (Row.encode T) (rows T) (↑(codes T) : Set (Bool × Key)) := by
    intro r le
    change r.t ≤ T at le
    change Row.encode T r ∈ codes T
    rw [codes,Row.encode]
    split
    · exact mem_product.mpr ⟨mem_univ _,r.first_mem le (by assumption)⟩
    · exact mem_product.mpr ⟨mem_univ _,r.second_mem le ((r.split le).resolve_left (by assumption))⟩
  have inj := (Row.injective T).injOn (s := rows T)
  refine ⟨Set.Finite.of_injOn maps inj (codes T).finite_toSet,?_⟩
  rw [← card_codes,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn (Row.encode T) maps inj (codes T).finite_toSet

theorem limit_cube {T : ℕ} (p : 0 < T) : (limit T+1)^3 ≤ 512*T^2 := by
  have h : limit T ^ 3 ≤ 64*T^2 := Nat.pow_nthRoot_le (.inl (by decide))
  have lt : 1 ≤ limit T := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    (by rw [one_pow]; exact Nat.mul_pos (by decide) (pow_pos p 2))
  calc
    _ ≤ (2*limit T)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*limit T^3 := by ring
    _ ≤ 8*(64*T^2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem cube_bound {T : ℕ} (p : 0 < T) :
    count T ^ 3 ≤ 4096*T^2*envelope (height T)^12 := by
  calc
    _ ≤ (2*(limit T+1)*envelope (height T)^4)^3 := Nat.pow_le_pow_left (bound T).2 _
    _ = 8*(limit T+1)^3*envelope (height T)^12 := by ring
    _ ≤ 8*(512*T^2)*envelope (height T)^12 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (limit_cube p))
    _ = _ := by ring

/-- This is a bound for the full list of rows, including repeated products.
The exponent on the count is 3k and the exponent on T is 2k+1. -/
theorem two_thirds {k : ℕ} (hk : 0 < k) :
    ∃ C : ℕ, ∀ T : ℕ, 0 < T → count T ^ (3*k) ≤ C*T^(2*k+1) := by
  obtain ⟨C,H⟩ := height_power (Nat.mul_pos (by decide : 0 < 12) hk)
  refine ⟨4096^k*C,fun T p => ?_⟩
  calc
    _ = (count T^3)^k := by rw [pow_mul]
    _ ≤ (4096*T^2*envelope (height T)^12)^k := Nat.pow_le_pow_left (cube_bound p) _
    _ = 4096^k*(T^2)^k*envelope (height T)^(12*k) := by rw [pow_mul]; ring
    _ ≤ 4096^k*(T^2)^k*(C*T) := Nat.mul_le_mul_left _ (H T)
    _ = _ := by rw [pow_succ T (2*k),pow_mul]; ring

end ErdosStraus.Mixed
