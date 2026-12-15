module

public import ErdosStraus.Opposite
import Mathlib.Algebra.GCDMonoid.Nat

/-! Classify the third denominator choice for primes p = 1 modulo 12.
The only finite enumeration in the proof is over pairs of remainders. -/
public section
namespace ErdosStraus

@[expose] def rem11 (d : ℕ) : Fin 11 := ⟨d % 11, Nat.mod_lt _ (by decide)⟩

abbrev InQ11 (r : Fin 11) : Prop := r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9
abbrev InE11 (r : Fin 11) : Prop := r = 1 ∨ r = 2 ∨ r = 6

private theorem rem_add (a b : ℕ) : rem11 (a+b) = rem11 a + rem11 b := by
  apply Fin.ext
  exact Nat.add_mod a b 11

private theorem rem_mul (a b : ℕ) : rem11 (a*b) = rem11 a * rem11 b := by
  apply Fin.ext
  exact Nat.mul_mod a b 11

private theorem rem_three : rem11 3 = 3 := rfl

private theorem dvd11 (a : ℕ) : 11 ∣ a ↔ rem11 a = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

private abbrev pair11 (r s : Fin 11) : Prop := r+s = 0 ∨ 1+4*r*s = 0
private abbrev good11 (r s : Fin 11) : Prop :=
  pair11 r s ∨ pair11 (3*r) s ∨ pair11 r (3*s) ∨ pair11 (3*r) (3*s)

private theorem pair_iff (u v : ℕ) :
    (11 ∣ u+v ∨ 11 ∣ 1+4*u*v) ↔ pair11 (rem11 u) (rem11 v) := by
  simp only [dvd11, rem_add, rem_mul]
  rfl

set_option maxHeartbeats 1200000 in
private theorem necessary : ∀ r s : Fin 11, good11 r s →
    (¬ InQ11 r ∨ ¬ InQ11 s) ∧ (¬ InE11 r ∨ ¬ InE11 s) := by decide

-- The divisor 1 is always available, so one of three pairs suffices.
set_option maxHeartbeats 1200000 in
private theorem sufficient : ∀ r s : Fin 11, r ≠ 0 → s ≠ 0 →
    ¬ InQ11 r → ¬ InE11 s → good11 r s ∨ good11 r 1 ∨ good11 s 1 := by decide

private theorem triple_dvd {u m : ℕ} (hu : u ∣ 3*m) :
    ∃ r, r ∣ m ∧ (u = r ∨ u = 3*r) := by
  obtain ⟨i, r, hi, hr, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hu
  refine ⟨r, hr, ?_⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hi with rfl | rfl <;> simp

private theorem lift_pair {m r s : ℕ} (hr : r ∣ m) (hs : s ∣ m)
    (g : good11 (rem11 r) (rem11 s)) :
    ∃ u v : ℕ, u ∣ 3*m ∧ v ∣ 3*m ∧ (11 ∣ u+v ∨ 11 ∣ 1+4*u*v) := by
  have g' : pair11 (rem11 r) (rem11 s) ∨ pair11 (rem11 (3*r)) (rem11 s) ∨
      pair11 (rem11 r) (rem11 (3*s)) ∨ pair11 (rem11 (3*r)) (rem11 (3*s)) := by
    simpa only [rem_mul, rem_three] using g
  have dr := Nat.dvd_mul_left_of_dvd hr 3
  have ds := Nat.dvd_mul_left_of_dvd hs 3
  have dr' := Nat.mul_dvd_mul_left 3 hr
  have ds' := Nat.mul_dvd_mul_left 3 hs
  rcases g' with h | h | h | h
  · exact ⟨_, _, dr, ds, (pair_iff _ _).mpr h⟩
  · exact ⟨_, _, dr', ds, (pair_iff _ _).mpr h⟩
  · exact ⟨_, _, dr, ds', (pair_iff _ _).mpr h⟩
  · exact ⟨_, _, dr', ds', (pair_iff _ _).mpr h⟩

/-- For x = (p+11)/4 = 3m, success is equivalent to escaping both sets.
The two witnessing divisors of m may be the same. -/
theorem third_slice_iff {p m : ℕ} (hp : p.Prime) (hlt : 11 < p) (eq : 12*m = p+11) :
    Slice p (3*m) ↔ (∃ r, r ∣ m ∧ ¬ InQ11 (rem11 r)) ∧
                    (∃ s, s ∣ m ∧ ¬ InE11 (rem11 s)) := by
  have hs : 4*(3*m) = p+11 := by omega
  rw [slice_iff_two_tests hp (by decide) hlt hs]
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    obtain ⟨r, hr, ur⟩ := triple_dvd hu
    obtain ⟨s, hs', vs⟩ := triple_dvd hv
    have w := (pair_iff u v).mp h
    have good : good11 (rem11 r) (rem11 s) := by
      rcases ur with rfl | rfl <;> rcases vs with rfl | rfl
      · exact Or.inl w
      · exact Or.inr (Or.inr (Or.inl (by simpa only [rem_mul, rem_three] using w)))
      · exact Or.inr (Or.inl (by simpa only [rem_mul, rem_three] using w))
      · exact Or.inr (Or.inr (Or.inr (by simpa only [rem_mul, rem_three] using w)))
    obtain ⟨hq, he⟩ := necessary _ _ good
    exact ⟨hq.elim (fun hn => ⟨r, hr, hn⟩) (fun hn => ⟨s, hs', hn⟩),
           he.elim (fun hn => ⟨r, hr, hn⟩) (fun hn => ⟨s, hs', hn⟩)⟩
  · rintro ⟨⟨r, hr, hq⟩, ⟨s, hs', he⟩⟩
    have nz {d : ℕ} (hd : d ∣ m) : rem11 d ≠ 0 := by
      intro h
      have dm := dvd_trans ((dvd11 d).mpr h) hd
      have dp : 11 ∣ p := (Nat.dvd_add_iff_left (dvd_refl 11)).mpr
        (by rw [← eq]; exact Nat.dvd_mul_left_of_dvd dm 12)
      rcases (Nat.dvd_prime hp).mp dp with h | h <;> omega
    rcases sufficient _ _ (nz hr) (nz hs') hq he with h | h | h
    · exact lift_pair hr hs' h
    · exact lift_pair hr (one_dvd m) h
    · exact lift_pair hs' (one_dvd m) h

end ErdosStraus
