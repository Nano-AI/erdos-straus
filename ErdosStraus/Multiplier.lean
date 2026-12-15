module

public import ErdosStraus.Gap
import Mathlib.Tactic.NormNum.Prime

/-! Move across first denominators at fixed multiplier m.
Write y = p*Y, z = p*Z. The scaled equations Y+Z = a*m, Y*Z = x*m
give the same factorization as Elsholtz–Tao (2.21), with m = c²d. -/
public section
namespace ErdosStraus

@[expose] def AtMultiplier (p m : ℕ) : Prop :=
  ∃ x a : ℕ, 4*x = p+a ∧ Level x a m

/-- In the small-shift range this parametrizes exactly those solutions
where both larger denominators are multiples of p. -/
theorem scaled_iff_level {p x a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hap : a < p) (hs : 4*x = p+a) :
    (∃ Y Z : ℕ, 0 < Y ∧ Y < Z ∧
      4*x*(p*Y)*(p*Z) = p*(p*Y*(p*Z)+x*(p*Z)+x*(p*Y))) ↔
    ∃ m, 0 < m ∧ Level x a m := by
  constructor
  · rintro ⟨Y,Z,hY,hYZ,eq⟩
    have curve : a*Y*Z = x*(Y+Z) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
      calc
        _ = a*(p*Y)*(p*Z) := by ring
        _ = p*x*(p*Y+p*Z) := slice_equation hs eq
        _ = _ := by ring
    have cop := (Nat.coprime_mul_iff_right.mp (shift_coprime hp ha hap hs)).2
    obtain ⟨m,hm,s,t⟩ := level_of_curve hY hYZ ha cop curve
    exact ⟨m,hm,Y,Z,hY,hYZ,s,t⟩
  · rintro ⟨m,_,Y,Z,hY,hYZ,s,t⟩
    refine ⟨Y,Z,hY,hYZ,?_⟩
    have curve : a*Y*Z = x*(Y+Z) := by rw [mul_assoc,t,s]; ring
    calc
      _ = p^2*(p*(Y*Z)+a*Y*Z) := by rw [hs]; ring
      _ = _ := by rw [curve]; ring

/-- A multiplier can only produce a solution beyond a sharp threshold.
For a fixed m, the left hand side grows quadratically in the shift. -/
theorem multiplier_threshold {x a m : ℕ} (hx : 0 < x) (hm : 0 < m)
    (h : Level x a m) : 4*x < a^2*m := by
  obtain ⟨k,hk,eq⟩ := (level_iff_square hx hm).mp h
  apply Nat.lt_of_mul_lt_mul_right (a := m)
  calc
    _ = 4*(x*m) := by ring
    _ < k^2+4*(x*m) := Nat.lt_add_of_pos_left (by positivity)
    _ = _ := by rw [← eq]; ring

/-- No overlap of the two search windows for sufficiently large p. -/
theorem separated_windows {p x a m A M : ℕ} (hm : 0 < m) (hs : 4*x = p+a)
    (ha : a ≤ A) (hM : m ≤ M) (large : A^2*M ≤ p) : ¬ Level x a m := by
  intro hit
  have hx : 0 < x := by
    obtain ⟨u,v,hu,hv,_,h⟩ := hit
    have := Nat.mul_pos hu (hu.trans hv)
    by_contra! h0
    rw [show x = 0 by omega,zero_mul] at h
    omega
  have lt := multiplier_threshold hx hm hit
  have le := Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hM
  omega

private theorem product_equation {p m Y Z : ℕ} (hy : 0 < Y) (hz : 0 < Z) :
    (4*Y-1)*(4*Z-1) = 4*p*m+1 ↔ 4*Y*Z = Y+Z+p*m := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hz)
  rw [show 4*i.succ-1 = 4*i+3 by omega, show 4*j.succ-1 = 4*j+3 by omega]
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

/-- One factorization covers every possible x at this m. The extra
condition m ∣ Y² is necessary, even when both factors are 3 modulo 4. -/
theorem multiplier_iff_factors {p m : ℕ} (hm : 0 < m) :
    AtMultiplier p m ↔ ∃ Y Z : ℕ, 0 < Y ∧ Y < Z ∧
      (4*Y-1)*(4*Z-1) = 4*p*m+1 ∧ m ∣ Y^2 := by
  constructor
  · rintro ⟨x,a,hs,Y,Z,hy,hyz,s,t⟩
    refine ⟨Y,Z,hy,hyz,(product_equation hy (hy.trans hyz)).mpr ?_,?_⟩
    · calc
        _ = 4*x*m := by rw [mul_assoc 4 Y Z,t]; ring
        _ = _ := by rw [hs,s]; ring
    · have h : Y^2+x*m = m*(Y*a) := by
        rw [← t]
        calc
          _ = Y*(Y+Z) := by ring
          _ = _ := by rw [s]; ring
      exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left m x)).mpr ⟨Y*a,h⟩
  · rintro ⟨Y,Z,hy,hyz,hf,hd⟩
    have eq := (product_equation hy (hy.trans hyz)).mp hf
    have dvd : m ∣ Y*Z := by
      have h : Y^2+p*m*Y+Y*Z = Y^2*(4*Z) := by
        calc
          _ = (Y+Z+p*m)*Y := by ring
          _ = _ := by rw [← eq]; ring
      exact (Nat.dvd_add_iff_right (dvd_add hd (Nat.dvd_mul_right_of_dvd
        (Nat.dvd_mul_left m p) Y))).mpr (h ▸ Nat.dvd_mul_right_of_dvd hd (4*Z))
    obtain ⟨x,hx⟩ := dvd
    rw [mul_comm m x] at hx
    have h : 4*x*m = Y+Z+p*m := by rw [mul_assoc, ← hx, ← mul_assoc, eq]
    have le : p ≤ 4*x := Nat.le_of_mul_le_mul_right (by omega : p*m ≤ 4*x*m) hm
    obtain ⟨a,hs⟩ := Nat.exists_eq_add_of_le le
    rw [hs,add_mul] at h
    exact ⟨x,a,hs,Y,Z,hy,hyz,by omega,hx⟩

/-- Every successful multiplier gives a strictly ordered triple. -/
theorem multiplier_solution {p x a m Y Z : ℕ} (hp : 0 < p)
    (hs : 4*x = p+a) (hy : 0 < Y) (hyz : Y < Z) (s : Y+Z = a*m) (t : Y*Z = x*m) :
    x < p*Y ∧ p*Y < p*Z ∧
    4 / (p : ℚ) = 1 / (x : ℚ) + 1 / ((p*Y : ℕ) : ℚ) + 1 / ((p*Z : ℕ) : ℚ) := by
  have hx : 0 < x := by omega
  have hz := hy.trans hyz
  have eq : 4*Y*Z = Y+Z+p*m := by
    calc
      _ = 4*x*m := by rw [mul_assoc 4 Y Z,t]; ring
      _ = _ := by rw [hs,s]; ring
  have bound : Z < p*m := by
    have := Nat.mul_le_mul_right Z (show 4 ≤ 4*Y by omega)
    omega
  have curve : a*Y*Z = x*(Y+Z) := by rw [mul_assoc,t,s]; ring
  refine ⟨?_,Nat.mul_lt_mul_of_pos_left hyz hp,
    (fractions_iff hp hx (Nat.mul_pos hp hy) (Nat.mul_pos hp hz)).mpr ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := m)
    calc
      _ = Y*Z := t.symm
      _ < Y*(p*m) := Nat.mul_lt_mul_of_pos_left bound hy
      _ = _ := by ring
  · calc
      _ = p^2*(p*(Y*Z)+a*Y*Z) := by rw [hs]; ring
      _ = _ := by rw [curve]; ring

/-- 4517 is prime, so m = 1 fails for every first denominator at p = 1129. -/
theorem no_first_multiplier_1129 : ¬ AtMultiplier 1129 1 := by
  intro h
  obtain ⟨Y,Z,hy,hyz,eq,_⟩ := (multiplier_iff_factors (by decide : 0 < 1)).mp h
  have dvd : 4*Y-1 ∣ 4517 := ⟨4*Z-1,eq.symm⟩
  have hlt : 4*Y-1 < 4517 := by
    have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 4*Z-1) (by omega : 0 < 4*Y-1)
    rw [mul_one,eq] at this
    exact this
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 4517)).mp dvd with h | h <;> omega

end ErdosStraus
