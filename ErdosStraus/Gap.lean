module

public import ErdosStraus.Opposite
public import ErdosStraus.Taylor

/-! The scaled Taylor error gives a perfect-square test. Its index t
specifies the sum of the two denominators as a*t. -/
public section
namespace ErdosStraus

/-- Positive integers with prescribed sum a*t and product b*t. -/
@[expose] def Level (b a t : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ u < v ∧ u+v = a*t ∧ u*v = b*t

/-- For fixed t, the square root is v-u. Use addition to avoid truncated
subtraction when the would-be discriminant is negative. -/
theorem level_iff_square {a b t : ℕ} (hb : 0 < b) (ht : 0 < t) :
    Level b a t ↔ ∃ k : ℕ, 0 < k ∧ (a*t)^2 = k^2 + 4*(b*t) := by
  constructor
  · rintro ⟨u,v,_,huv,hs,hp⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le huv.le
    refine ⟨k, by omega, ?_⟩
    rw [← hs, ← hp, hk]
    ring
  · rintro ⟨k,hk,h⟩
    have lt : k < a*t := by
      by_contra! bad
      have := Nat.pow_le_pow_left bad 2
      have : 0 < b*t := Nat.mul_pos hb ht
      omega
    have parity (i : ℕ) : i^2 % 2 = i % 2 := by
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one i with h' | h' <;> rw [h']
    have par : (a*t) % 2 = k % 2 := by
      rw [← parity, h, ← parity k]
      omega
    let u := (a*t-k)/2
    have hs : 2*u+k = a*t := by unfold u; omega
    refine ⟨u,u+k,by omega,by omega,by omega,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    apply Nat.add_left_cancel (n := k^2)
    rw [← h, ← hs]
    ring

/-- Coprimality forces the sum to be divisible by a. -/
theorem level_of_curve {a b u v : ℕ} (hu : 0 < u) (_huv : u < v)
    (ha : 0 < a) (cop : Nat.Coprime a b) (curve : a*u*v = b*(u+v)) :
    ∃ t : ℕ, 0 < t ∧ u+v = a*t ∧ u*v = b*t := by
  have dvd : a ∣ b*(u+v) := ⟨u*v, by rw [← curve, mul_assoc]⟩
  obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left dvd
  refine ⟨t, Nat.pos_of_ne_zero (fun h => by simp [h] at ht; omega), ht, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [← mul_assoc, curve, ht]
  ring

/-- The Taylor error e is restricted modulo a², and t*e must be a square. -/
theorem gap_square {a b y z : ℕ} (ha : 0 < a) (cop : Nat.Coprime a b)
    (hy : 0 < y) (hyz : y < z) (lo : b < a*y) (hi : a*y < 2*b)
    (curve : a*y*z = b*(y+z)) :
    ∃ t e : ℕ, 0 < t ∧ 0 < e ∧ y+z = a*t ∧ a^2*t = 4*b+e ∧
      (2*b-a*y)^2 = (a*y-b)*e ∧ (z-y)^2 = t*e := by
  obtain ⟨t,ht,hs,hp⟩ := level_of_curve hy hyz ha cop curve
  obtain ⟨e,he,hg,hd⟩ := tangent_identity lo hi curve
  have ae : a^2*t = 4*b+e := by rw [pow_two, mul_assoc, ← hs, hg]
  refine ⟨t,e,ht,he,hs,ae,hd,?_⟩
  have sum : (y+z)^2 = 4*(y*z)+t*e := by
    rw [hs,hp]
    calc
      _ = t*(a^2*t) := by ring
      _ = _ := by rw [ae]; ring
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hyz.le
  rw [hk,Nat.add_sub_cancel_left]
  apply Nat.add_left_cancel (n := 4*(y*z))
  rw [← sum,hk]
  ring

/-- An exact test for a small prime shift. No divisibility restriction
on y and z is imposed. -/
theorem slice_iff_gap_square {p x a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hap : a < p) (hs : 4*x = p+a) : Slice p x ↔
    ∃ t k : ℕ, 0 < t ∧ 0 < k ∧ (a*t)^2 = k^2 + 4*(p*x*t) := by
  have hx : 0 < x := by omega
  constructor
  · rintro ⟨y,z,hxy,hyz,h⟩
    have hy := hx.trans hxy
    have curve := slice_equation hs ((fractions_iff hp.pos hx hy (hy.trans hyz)).mp h)
    obtain ⟨t,ht,sum,prod⟩ := level_of_curve hy hyz ha (shift_coprime hp ha hap hs) curve
    obtain ⟨k,hk,eq⟩ := (level_iff_square (a := a) (Nat.mul_pos hp.pos hx) ht).mp
      ⟨y,z,hy,hyz,sum,prod⟩
    exact ⟨t,k,ht,hk,eq⟩
  · rintro ⟨t,k,ht,hk,h⟩
    obtain ⟨y,z,hy,hyz,sum,prod⟩ :=
      (level_iff_square (a := a) (Nat.mul_pos hp.pos hx) ht).mpr ⟨k,hk,h⟩
    have curve : a*y*z = p*x*(y+z) := by rw [mul_assoc,prod,sum]; ring
    have hxy : x < y := Nat.lt_of_mul_lt_mul_left (a := a) (by
      apply Nat.lt_of_mul_lt_mul_right (a := z)
      rw [curve]
      exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hap hx)
        (hy.trans hyz)).trans (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hp.pos hx)))
    refine ⟨y,z,hxy,hyz,(fractions_iff hp.pos hx hy (hy.trans hyz)).mpr ?_⟩
    rw [hs, add_mul, add_mul, curve]
    ring

end ErdosStraus
