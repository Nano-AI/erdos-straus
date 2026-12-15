module

public import ErdosStraus.SevenFifteen
public import ErdosStraus.ShiftEleven
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.ModEq

/-! Link the tests at consecutive denominators. -/
public section
namespace ErdosStraus

abbrev MordellClass (r : ℕ) : Prop :=
  r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529

-- Put x+1 = 2k. Then p = 8k−7 and k modulo 105 determines p modulo 840.
set_option maxRecDepth 4096 in
private theorem combine : ∀ k : Fin 105,
    ¬ 3 ∣ 8*k.val+833 → ¬ 5 ∣ 8*k.val+833 → ¬ 7 ∣ 8*k.val+833 →
    ¬ 3 ∣ 2*k.val → ¬ 5 ∣ 2*k.val+209 → ¬ 5 ∣ 2*k.val →
    ¬ 7 ∣ 2*k.val+1 → ¬ 7 ∣ 2*k.val+2 → ¬ 7 ∣ k.val+2 →
    MordellClass ((8*k.val+833) % 840) := by decide

/-- Both early choices failing already confines a prime to Mordell's six classes. -/
theorem first_two_force_mordell {p x : ℕ} (hp : p.Prime) (hlt : 7 < p)
    (hs : 4*x = p+3) (miss3 : ¬ Slice p x) (miss7 : ¬ Slice p (x+1)) :
    MordellClass (p % 840) := by
  have h7 : 4*(x+1) = p+7 := by omega
  have bad3 {d : ℕ} (hd : d ∣ x) : ¬ 3 ∣ d+1 := fun h =>
    miss3 ((slice_iff_two_tests hp (by decide) (by omega : 3 < p) hs).mpr
      ⟨d,1,hd,one_dvd _,Or.inl h⟩)
  have bad7 {d e : ℕ} (hd : d ∣ x+1) (he : e ∣ x+1) : ¬ 7 ∣ d+e := fun h =>
    miss7 ((slice_iff_two_tests hp (by decide) hlt h7).mpr ⟨d,e,hd,he,Or.inl h⟩)
  have prime3 : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have prime5 : ¬ 5 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have prime7 : ¬ 7 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have odd : ¬ 2 ∣ x := fun hd => bad3 hd (by decide)
  have even : 2 ∣ x+1 := by omega
  have hx5 : ¬ 5 ∣ x := fun hd => bad3 hd (by decide)
  have h5 : ¬ 5 ∣ x+1 := fun hd => bad7 hd even (by decide)
  have a := bad7 (dvd_refl (x+1)) (one_dvd _)
  have b := bad7 (dvd_refl (x+1)) even
  obtain ⟨k,hk⟩ := even
  have c := bad7 (show k ∣ x+1 from ⟨2, by omega⟩) (show 2 ∣ x+1 from ⟨k,hk⟩)
  have ek := Nat.mod_modEq k 105
  have e2 := ek.mul_left 2
  have ep : 8*(k%105)+833 ≡ p [MOD 840] := by
    apply ((ek.mul_left' 8).add_right 833).trans
    rw [show 8*k+833 = 840+p by omega]
    apply Nat.ModEq.symm
    exact Nat.modEq_modulus_add_iff.mpr (Nat.ModEq.refl p)
  have ex : 2*(k%105)+209 ≡ x [MOD 105] := by
    apply (e2.add_right 209).trans
    rw [show 2*k+209 = 105*2+x by omega]
    apply Nat.ModEq.symm
    exact Nat.modEq_modulus_mul_add_iff.mpr (Nat.ModEq.refl x)
  rw [← show (8*(k%105)+833)%840 = p%840 from ep]
  apply combine ⟨k%105,Nat.mod_lt _ (by decide)⟩
  · exact mt (ep.dvd_iff (by decide : 3 ∣ 840)).mp prime3
  · exact mt (ep.dvd_iff (by decide : 5 ∣ 840)).mp prime5
  · exact mt (ep.dvd_iff (by decide : 7 ∣ 840)).mp prime7
  · exact mt (e2.dvd_iff (by decide : 3 ∣ 105)).mp (hk ▸ bad3 (dvd_refl x))
  · exact mt (ex.dvd_iff (by decide : 5 ∣ 105)).mp hx5
  · exact mt (e2.dvd_iff (by decide : 5 ∣ 105)).mp (hk ▸ h5)
  · exact mt ((e2.add_right 1).dvd_iff (by decide : 7 ∣ 105)).mp (hk ▸ a)
  · exact mt ((e2.add_right 2).dvd_iff (by decide : 7 ∣ 105)).mp (hk ▸ b)
  · exact mt ((ek.add_right 2).dvd_iff (by decide : 7 ∣ 105)).mp c

/-- When the first two choices fail, the fourth choice is even.
Its test therefore reduces to a single check on its prime factors. -/
theorem fourth_after_two_misses {p x : ℕ} (hp : p.Prime) (hlt : 15 < p)
    (hs : 4*x = p+3) (miss3 : ¬ Slice p x) (miss7 : ¬ Slice p (x+1)) :
    Slice p (x+3) ↔ Outside 15 (x+3) (PowersOfTwo 15) := by
  have h := first_two_force_mordell hp (by omega) hs miss3 miss7
  unfold MordellClass at h
  exact fourth_slice_even_iff hp hlt (by omega) (by omega)

/-- The third miss further restricts p modulo 11 because m itself divides m. -/
theorem third_miss_restricts_p {p m : ℕ} (hp : p.Prime) (hlt : 11 < p)
    (eq : 12*m = p+11) (miss : ¬ Slice p (3*m)) :
    InQ11 (rem11 p) ∨ InE11 (rem11 p) := by
  have same : rem11 p = rem11 m := by
    apply Fin.ext
    change p % 11 = m % 11
    omega
  rw [same]
  by_contra h
  exact miss ((third_slice_iff hp hlt eq).mpr
    ⟨⟨m,dvd_refl _,fun hq => h (Or.inl hq)⟩,⟨m,dvd_refl _,fun he => h (Or.inr he)⟩⟩)

set_option maxRecDepth 4096 in
/-- For 2689 the first three choices fail, and 2+13 = 15 gives the fourth. -/
theorem first_hit_2689 : ¬ Slice 2689 673 ∧ ¬ Slice 2689 674 ∧ ¬ Slice 2689 675 ∧
    (676 < (139828 : ℕ) ∧ 139828 < (908882 : ℕ) ∧
     4 / (2689 : ℚ) = 1 / 676 + 1 / 139828 + 1 / 908882) := by
  have hp : Nat.Prime 2689 := by norm_num
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro h
    obtain ⟨r,hr,hr'⟩ := (first_slice_iff hp (by decide) (x := 673) (by decide)).mp h
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 673)).mp hr with rfl | rfl <;> omega
  · intro h
    obtain ⟨q,hq,dq,bad⟩ := (second_slice_iff hp (by decide) (x := 674)
      (by decide) (by decide)).mp h
    change q ∣ 2*337 at dq
    rcases hq.dvd_mul.mp dq with h2 | h337
    · have := (Nat.dvd_prime Nat.prime_two).mp h2
      rcases this with rfl | rfl <;> exact bad (by decide)
    · have := (Nat.dvd_prime (by norm_num : Nat.Prime 337)).mp h337
      rcases this with rfl | rfl <;> exact bad (by decide)
  · intro h
    obtain ⟨⟨r,hr,bad⟩,_⟩ := (third_slice_iff hp (by decide) (m := 225) (by decide)).mp h
    have table : ∀ d : Fin 226, d.val ∣ 225 → InQ11 (rem11 d.val) := by decide
    exact bad (table ⟨r, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hr)⟩ hr)
  · exact (fractions_iff (n := 2689) (x := 676) (y := 139828) (z := 908882)
      (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

end ErdosStraus
