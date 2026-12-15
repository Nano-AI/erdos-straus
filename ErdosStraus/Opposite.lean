module

public import ErdosStraus
import Mathlib.Algebra.GCDMonoid.Nat

/-! A slice of the surface contains an ordered integer point exactly when
two divisors of px have opposite remainders modulo the shift. -/
public section
namespace ErdosStraus

@[expose] def Slice (p x : ℕ) : Prop :=
  ∃ y z : ℕ, x < y ∧ y < z ∧
    4 / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

@[expose] def Opposite (a b : ℕ) : Prop :=
  ∃ u v : ℕ, u ∣ b ∧ v ∣ b ∧ a ∣ u + v

theorem shift_coprime {p x a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (hs : 4*x = p + a) : Nat.Coprime a (p*x) := by
  have cap : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap)).symm
  apply cap.mul_right
  refine Nat.coprime_of_dvd fun q hq hqa hqx => ?_
  have hqp : q ∣ p := (Nat.dvd_add_iff_left hqa).mpr (hs ▸ Nat.dvd_mul_left_of_dvd hqx 4)
  have contra := Nat.eq_one_of_dvd_one (show q ∣ 1 by
    rw [← cap.gcd_eq_one]; exact Nat.dvd_gcd hqa hqp)
  exact hq.ne_one contra

private theorem build_ordered {p x a u v k : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hap : a < p) (hs : 4*x = p + a)
    (hu : u ∣ p*x) (hv : v ∣ p*x) (hlt : v < u) (hk : u+v = a*k) :
    Slice p x := by
  have hb := Nat.mul_pos hp hx
  have hu' := Nat.pos_of_dvd_of_pos hu hb
  have hv' := Nat.pos_of_dvd_of_pos hv hb
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, hs'⟩ := hv
  have hpos : 0 < r := Nat.pos_of_ne_zero (fun h => by simp [h] at hr; omega)
  have hk' : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
  have hrs : r < s := Nat.lt_of_mul_lt_mul_left (a := v) (by
    rw [← hs', hr]; exact Nat.mul_lt_mul_of_pos_right hlt hpos)
  have hxy : x < r*k := Nat.lt_of_mul_lt_mul_left (a := a) (by
    calc
      a*x < p*x := Nat.mul_lt_mul_of_pos_right hap hx
      _ = u*r := hr
      _ < (u+v)*r := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = _ := by rw [hk]; ring)
  have hyz := Nat.mul_lt_mul_of_pos_right hrs hk'
  refine ⟨r*k, s*k, hxy, hyz, (fractions_iff hp hx (hx.trans hxy)
    ((hx.trans hxy).trans hyz)).mpr ?_⟩
  have rem : a*(r*k)*(s*k) = p*x*(r*k+s*k) := by
    calc
      _ = (a*k)*r*s*k := by ring
      _ = u*r*(s*k) + v*s*(r*k) := by rw [← hk]; ring
      _ = _ := by rw [← hr, ← hs']; ring
  rw [hs, add_mul, add_mul, rem]
  ring

/-- The small-shift range ensures x < y and excludes a repeated pair. -/
theorem slice_iff_opposite {p x a : ℕ} (hp : p.Prime) (ha : 2 < a)
    (hap : a < p) (hs : 4*x = p + a) : Slice p x ↔ Opposite a (p*x) := by
  have hx : 0 < x := by omega
  have cop := shift_coprime hp (by omega) hap hs
  constructor
  · rintro ⟨y, z, hy, hz, eq⟩
    obtain ⟨d, hd, hd'⟩ := divisor_of_solution (hx.trans hy) ((hx.trans hy).trans hz) hs
      ((fractions_iff hp.pos hx (hx.trans hy) ((hx.trans hy).trans hz)).mp eq)
    rw [pow_two] at hd
    obtain ⟨u, w, hu, hw, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have cw := Nat.Coprime.coprime_dvd_right hw cop
    obtain ⟨v, hv⟩ := hw
    refine ⟨u, v, hu, ⟨w, by rw [hv, mul_comm]⟩, cw.dvd_of_dvd_mul_left ?_⟩
    exact ⟨y, by rw [hd', hv]; ring⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    rcases lt_trichotomy v u with h | h | h
    · obtain ⟨k, hk⟩ := huv
      exact build_ordered hp.pos hx hap hs hu hv h hk
    · subst v
      rw [← two_mul] at huv
      have bad := (Nat.Coprime.coprime_dvd_right hu cop).dvd_of_dvd_mul_right huv
      exact (Nat.not_dvd_of_pos_of_lt (by decide) ha bad).elim
    · rw [add_comm] at huv
      obtain ⟨k, hk⟩ := huv
      exact build_ordered hp.pos hx hap hs hv hu h hk

/- Strip the factor p from the two divisors. If only one contains p,
write x = u*w. Then u + p*v ≡ u*(1+4*w*v) modulo a. -/
private theorem strip_p {p a u w v : ℕ} (hs : 4*(u*w) = p+a)
    (cop : a.Coprime u) : a ∣ u+p*v ↔ a ∣ 1+4*w*v := by
  have h : u+p*v+a*v = u*(1+4*w*v) := by
    calc
      _ = u+(p+a)*v := by ring
      _ = _ := by rw [← hs]; ring
  rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right a v), h]
  exact ⟨cop.dvd_of_dvd_mul_left, fun h' => Nat.dvd_mul_left_of_dvd h' u⟩

/-- The two cases distinguish a sum from a product of divisors of x. -/
theorem slice_iff_two_tests {p x a : ℕ} (hp : p.Prime) (ha : 2 < a)
    (hap : a < p) (hs : 4*x = p + a) : Slice p x ↔
    ∃ u v : ℕ, u ∣ x ∧ v ∣ x ∧ (a ∣ u+v ∨ a ∣ 1+4*u*v) := by
  rw [slice_iff_opposite hp ha hap hs]
  obtain ⟨cp, cx⟩ := Nat.coprime_mul_iff_right.mp (shift_coprime hp (by omega) hap hs)
  have mixed {r s : ℕ} (hr : r ∣ x) (hs' : s ∣ x) (h : a ∣ r+p*s) :
      ∃ u v : ℕ, u ∣ x ∧ v ∣ x ∧ (a ∣ u+v ∨ a ∣ 1+4*u*v) := by
    have cr := Nat.Coprime.coprime_dvd_right hr cx
    obtain ⟨w,rfl⟩ := hr
    exact ⟨w, s, Nat.dvd_mul_left w r, hs', Or.inr ((strip_p hs cr).mp h)⟩
  constructor
  · rintro ⟨d, e, hd, he, h⟩
    obtain ⟨i, u, hi, hu, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨j, v, hj, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul he
    rcases hp.eq_one_or_self_of_dvd i hi with rfl | rfl <;>
      rcases hp.eq_one_or_self_of_dvd j hj with rfl | rfl <;> try simp only [one_mul] at h
    · exact ⟨u,v,hu,hv,Or.inl h⟩
    · exact mixed hu hv h
    · rw [add_comm] at h
      exact mixed hv hu h
    · rw [← mul_add] at h
      exact ⟨u,v,hu,hv,Or.inl (cp.dvd_of_dvd_mul_left h)⟩
  · rintro ⟨u,v,hu,hv,h | h⟩
    · exact ⟨u,v,Nat.dvd_mul_left_of_dvd hu p,Nat.dvd_mul_left_of_dvd hv p,h⟩
    · obtain ⟨r,hr⟩ := hu
      rw [mul_comm] at hr
      subst x
      have dr := Nat.dvd_mul_right r u
      exact ⟨r,p*v,Nat.dvd_mul_left_of_dvd dr p,Nat.mul_dvd_mul_left p hv,
        (strip_p hs (Nat.Coprime.coprime_dvd_right dr cx)).mpr h⟩

end ErdosStraus
