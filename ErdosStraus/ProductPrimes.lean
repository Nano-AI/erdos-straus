module

public import ErdosStraus.TypeIWindow
import Mathlib.Data.Nat.ModEq

/-! Redundancy among the product and denominator searches. -/
public section
namespace ErdosStraus
open scoped NumberTheorySymbols

/-- In the first h-window the only choice is u = c = 1.
Every odd divisor 3 mod 4 of p+1 gives a solution. -/
theorem first_product_iff {p : ℕ} (hp : p.Prime) (hm : p%4 = 1) :
    ProductHit p 1 ↔ ∃ a : ℕ, a ∣ p+1 ∧ a%4 = 3 := by
  constructor
  · rintro ⟨u,c,d,a,hu,hc,hd,ha,ap,hs,dv,hit⟩
    rcases hit with g | h
    · have sign := product_nonresidue hp hm hu hc hd ha ap hs dv
      have one : d = 1 := Nat.eq_one_of_dvd_one ⟨c,by rw [mul_comm,g]⟩
      simp [one] at sign
    · have one : u = 1 := Nat.eq_one_of_dvd_one ⟨c,h.symm⟩
      rw [one,one_mul] at h
      rw [one,mul_one,h] at dv
      exact ⟨a,dv,by omega⟩
  · rintro ⟨a,dv,rem⟩
    obtain ⟨b,he⟩ := dv
    have large : 1 < b := by
      by_contra! h
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> simp at he; omega
    have := Nat.mul_le_mul_left a large
    refine ⟨1,1,(p+a)/4,a,by decide,by decide,by omega,by omega,by omega,?_,?_,Or.inr rfl⟩
    · simp only [one_mul]; omega
    · rw [mul_one]; exact ⟨b,he⟩

/-- If a prime index r = 3 mod 4 divides p−1, the product search at r
cannot be the first success. A denominator search already wins at (r+1)/4. -/
theorem prime_product_redundant {p r : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hr : r.Prime) (mod4 : r%4 = 3) (lt : r < p) (cong : p%r = 1)
    (hit : ProductHit p r) : WindowHit p ((r+1)/4) := by
  obtain ⟨u,c,d,a,hu,hc,hd,ha,ap,hs,dv,g | h⟩ := hit
  · have sign := product_nonresidue hp hm hu hc hd ha ap hs dv
    have dr : d ∣ r := ⟨c,by rw [mul_comm,g]⟩
    rcases (Nat.dvd_prime hr).mp dr with one | same
    · simp [one] at sign
    · rw [same,jacobiSym.quadratic_reciprocity_one_mod_four'
        (Nat.odd_iff.mpr (by omega)) hm,jacobiSym.mod_left,← Int.natCast_mod,
        cong,Nat.cast_one,jacobiSym.one_left] at sign
      omega
  have rem : a%4 = 3 := by omega
  have cp : a.Coprime 4 := by
    have ca := (Nat.coprime_mul_iff_right.mp (shift_coprime hp ha ap hs)).1
    have cs : a.Coprime (4*(u*c*d)) := by
      rw [hs,add_comm]; exact Nat.coprime_self_add_right.mpr ca
    exact (Nat.coprime_mul_iff_right.mp cs).1
  have opp : r ∣ a+1 := by
    have e : p ≡ 1 [MOD r] := cong.trans (Nat.mod_eq_of_lt hr.one_lt).symm
    have dv' : r ∣ a+p := by rw [add_comm,← hs,h]; exact Nat.dvd_mul_left_of_dvd (dvd_mul_right r d) _
    exact ((e.add_left a).dvd_iff (dvd_refl r)).mp dv'
  rcases (Nat.dvd_prime hr).mp (show u ∣ r from ⟨c,h.symm⟩) with one | same
  · rw [one,one_mul] at h
    rw [one,mul_one,h] at dv
    have sh : 4*(p/4+(r+1)/4) = p+r := by omega
    rw [← sh] at dv
    exact Or.inl ((slice_iff_two_tests hp (by omega) lt sh).mpr
      ⟨a,1,cp.dvd_of_dvd_mul_left dv,one_dvd _,Or.inl opp⟩)
  · rw [same] at h
    have one : c = 1 := Nat.eq_of_mul_eq_mul_left hr.pos (by simpa using h)
    rw [one,same] at dv
    let Z := (p*r+1)/4
    have sh : 4*Z = p*r+1 := by
      have mod : p*r%4 = 3 := by rw [Nat.mul_mod,hm,mod4]
      unfold Z; omega
    rw [← sh] at dv
    obtain ⟨b,hb⟩ := cp.dvd_of_dvd_mul_left dv
    have pos : 0 < b := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hb; omega)
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [show 4*((r+1)/4)-1 = r by omega]
    refine ⟨Z,b,sh,pos,?_,?_,?_⟩
    · rw [hb]; simpa using Nat.mul_lt_mul_of_pos_right (show 1 < a by omega) pos
    · exact dvd_trans (show b ∣ Z by rw [hb]; exact dvd_mul_left _ _) (dvd_pow_self _ (by decide))
    · rw [hb,← add_one_mul]; exact Nat.dvd_mul_right_of_dvd opp _

end ErdosStraus
