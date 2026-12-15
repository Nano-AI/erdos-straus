module

public import ErdosStraus.PowerAssemble

/-!
An explicit square grid of admissible indices inside the divisors of
15^j. This yields a lower bound growing faster than any prescribed
power of the exponent without a prime number theorem.
-/
public section
namespace ErdosStraus.Powers
open Finset
variable {B m P j i h : ℕ}

theorem grid_index (i h : ℕ) : Index (3^(i+1)*5^(h+1)) := by
  have dv : 15 ∣ 3^(i+1)*5^(h+1) :=
    Nat.mul_dvd_mul (dvd_pow_self 3 (Nat.succ_ne_zero i))
      (dvd_pow_self 5 (Nat.succ_ne_zero h))
  have lo := Nat.le_of_dvd (by positivity) dv
  refine ⟨by omega,?_⟩
  intro q hq d
  rcases hq.dvd_mul.mp d with two | rest
  · have : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp two).resolve_left hq.ne_one
    exact ⟨3,by omega,by rw [this]; decide,by omega⟩
  rcases hq.dvd_mul.mp rest with three | five
  · have : q = 3 := ((Nat.dvd_prime Nat.prime_three).mp (hq.dvd_of_dvd_pow three)).resolve_left
      hq.ne_one
    exact ⟨5,by omega,by rw [this]; decide,by omega⟩
  · have : q = 5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (hq.dvd_of_dvd_pow five)).resolve_left hq.ne_one
    exact ⟨6,by omega,by rw [this]; decide,by omega⟩

private theorem separate {a b c d : ℕ} (e : 3^a*5^b = 3^c*5^d) : a ≤ c := by
  have co := (show Nat.Coprime 3 5 by decide).pow_left a |>.pow_right d
  have dv : 3^a ∣ 3^c := co.dvd_of_dvd_mul_right (by rw [← e]; exact dvd_mul_right _ _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (Nat.le_of_dvd (by positivity) dv)

private def indexAt (x : ℕ × ℕ) := 3^(x.1+1)*5^(x.2+1)

private theorem grid_injective : Function.Injective indexAt := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  change 3^(a+1)*5^(b+1) = 3^(c+1)*5^(d+1) at e
  have f := separate e
  have g := separate e.symm
  obtain rfl : a=c := by omega
  have eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(a+1)) e
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp eq.le
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp eq.ge
  congr 1
  omega

theorem grid (j : ℕ) :
    ∃ S : Finset ℕ, S.card = j^2 ∧ ∀ e ∈ S, Index e ∧ e ∣ 15^j := by
  refine ⟨((range j) ×ˢ (range j)).image indexAt,?_,?_⟩
  · rw [card_image_iff.mpr grid_injective.injOn,card_product,card_range,pow_two]
  intro e he
  obtain ⟨⟨i,h⟩,mem,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hh⟩ := mem_product.mp mem
  refine ⟨grid_index i h,?_⟩
  rw [show 15^j = 3^j*5^j by rw [← mul_pow]; rfl]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ (mem_range.mp hi)) (pow_dvd_pow _ (mem_range.mp hh))

/-- A single congruence at an auxiliary exponent s suffices. All the
solutions have their first entry prime to B, contradicting any explanation
that obtains them by multiplying all entries by a factor of B. -/
theorem grid_pack {s r : ℕ} (b : 1 < B) (hm : 0 < m) (hp : 0 < P)
    (hs : 0 < s) (dr : r ∣ B^s+1) (res : m ∣ P+r)
    (room : B^(s*15^j+1) ∣ P) :
    Pack B m P (2^(j^2+1-m)) := by
  obtain ⟨S,h,idx⟩ := grid j
  rw [← h]
  exact pack_of_indices b hm hp hs ((by decide : Odd 15).pow) dr res room idx

end ErdosStraus.Powers
