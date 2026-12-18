module

public import ErdosStraus.NestedForms
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The number ahk − a − k is a three-term continuant: the determinant of the
tridiagonal matrix with diagonal a, h, k and ones beside it, and the corner of
the word T^a S T^h S T^k S in the modular group. The bottom-left corner of that
word is hk − 1, so the one-divisor test says n is the corner of a three-letter
word in Γ₀(4), and in Γ₁(4) when n ≡ 1 modulo 4. The classical family is the word whose middle letter is a
multiple of 4.

The test is also a congruence: n ≡ −k modulo hk − 1 with 4 dividing hk − 1.
When n ≡ 1 modulo 4 both h and k are 3 modulo 4. Two steps of division by
excess that end at remainder 1 cover both families at once. The number 105 is
not a square, is 1 modulo 4, and fails the test.
-/
public section
namespace ErdosStraus.Nested
open Coordinate Matrix ModularGroup

/-- The three-term continuant as a tridiagonal determinant. -/
theorem det_tridiagonal (a h k : ℤ) :
    (!![a, 1, 0; 1, h, 1; 0, 1, k] : Matrix (Fin 3) (Fin 3) ℤ).det = a*h*k - a - k := by
  simp [det_fin_three]

/-- The word T^a S T^h S T^k S in the modular group. -/
@[expose] def word (a h k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  T^a * S * T^h * S * T^k * S

theorem word_entries (a h k : ℤ) :
    (word a h k : Matrix (Fin 2) (Fin 2) ℤ) = !![a*h*k - a - k, -(a*h - 1); h*k - 1, -h] := by
  simp only [word, SpecialLinearGroup.coe_mul, coe_T_zpow, coe_S, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem corner {n a h k : ℕ} :
    (word a h k : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (n : ℤ) ↔ h*k*a = n+k+a := by
  rw [word_entries]
  simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one]
  constructor
  · intro e
    have : ((h*k*a : ℕ) : ℤ) = n+k+a := by push_cast; linarith
    exact_mod_cast this
  · intro e
    have := congrArg (Nat.cast : ℕ → ℤ) e
    push_cast at this; linarith

private theorem low {a h k : ℕ} :
    word a h k ∈ CongruenceSubgroup.Gamma0 4 ↔ h*k % 4 = 1 := by
  rw [CongruenceSubgroup.Gamma0_mem, word_entries]
  simp only [of_apply, cons_val', cons_val_one, cons_val_zero, empty_val', cons_val_fin_one]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, show ((h : ℤ)*k) = ((h*k : ℕ) : ℤ) by push_cast; rfl]
  generalize h*k = P
  omega

/-- The test: n is the corner of a three-letter word that lies in Γ₀(4). -/
theorem test_iff_word {n : ℕ} :
    Test n ↔ ∃ a h k : ℕ, 0 < a ∧ word a h k ∈ CongruenceSubgroup.Gamma0 4 ∧
      (word a h k : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (n : ℤ) := by
  rw [test_iff_cubic]
  constructor
  · rintro ⟨h,k,a,pa,e,m⟩
    exact ⟨a,h,k,pa,low.mpr m,corner.mpr e⟩
  · rintro ⟨a,h,k,pa,m,e⟩
    exact ⟨h,k,a,pa,corner.mp e,low.mp m⟩

/-- The classical family: the middle exponent is a multiple of 4. -/
theorem rep_of_word {n A b c : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (e : (word b (4*A) c : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (n : ℤ)) :
    Represents n (A*b*c) (n*(A*b)) (n*(A*c)) := by
  have e' := corner.mp (show (word b ((4*A : ℕ) : ℤ) c : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = n by
    push_cast; exact e)
  exact rep_of_cubic_four hn hb hc (by linarith)

/-- The test as a system of congruences: n ≡ −k modulo hk−1. -/
theorem test_iff_cover {n : ℕ} :
    Test n ↔ ∃ h k m, 0 < m ∧ m + 1 = h*k ∧ 4 ∣ m ∧ m ∣ n + k := by
  constructor
  · rintro ⟨g,k,hg,⟨h,eh⟩,d⟩
    exact ⟨h,k,4*g,by omega,by rw [eh,mul_comm],dvd_mul_right 4 g,d⟩
  · rintro ⟨h,k,m,pm,e,⟨g,rfl⟩,d⟩
    exact ⟨g,k,by omega,⟨h,by rw [e,mul_comm]⟩,d⟩

theorem cubic_mod_four {n h k a : ℕ} (hn : n % 4 = 1) (e : h*k*a = n+k+a)
    (m : h*k % 4 = 1) : h % 4 = 3 ∧ k % 4 = 3 := by
  have t : h*k*a % 4 = a % 4 := by rw [Nat.mul_mod, m, one_mul, Nat.mod_mod]
  have k3 : k % 4 = 3 := by omega
  refine ⟨?_,k3⟩
  rw [Nat.mul_mod, k3] at m
  have := Nat.mod_lt h (show 0 < 4 by norm_num)
  interval_cases h % 4 <;> omega

/-- For n ≡ 1 mod 4 the word lies in Γ₁(4), not only in Γ₀(4). -/
theorem test_iff_word_one {n : ℕ} (hn : n % 4 = 1) :
    Test n ↔ ∃ a h k : ℕ, 0 < a ∧ word a h k ∈ CongruenceSubgroup.Gamma1 4 ∧
      (word a h k : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (n : ℤ) := by
  constructor
  · intro t
    obtain ⟨h,k,a,pa,e,m⟩ := test_iff_cubic.mp t
    have h3 := (cubic_mod_four hn e m).1
    have c : (word a h k : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (n : ℤ) := corner.mpr e
    refine ⟨a,h,k,pa,(CongruenceSubgroup.Gamma1_mem 4 _).mpr ⟨?_,?_,low.mpr m⟩,c⟩
    · rw [c, ← Int.cast_one, ZMod.intCast_eq_intCast_iff']
      omega
    · rw [word_entries]
      simp only [of_apply, cons_val', cons_val_one, empty_val', cons_val_fin_one]
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
      omega
  · rintro ⟨a,h,k,pa,m,e⟩
    exact test_iff_word.mpr ⟨a,h,k,pa,((CongruenceSubgroup.Gamma1_mem 4 _).mp m).2.2,e⟩

/-- Two steps of division by excess that end at remainder 1. -/
@[expose] def Excess (n : ℕ) : Prop :=
  ∃ q r, 0 < r ∧ q ∣ n + r ∧ r ∣ q + 1 ∧ (4 ∣ q ∨ 4*r ∣ q+1)

theorem excess_iff_cubic {n : ℕ} :
    Excess n ↔ ∃ H b c, 0 < b ∧ 0 < c ∧ H*b*c = n+b+c ∧ (4 ∣ H ∨ H*b % 4 = 1) := by
  constructor
  · rintro ⟨q,r,pr,⟨c,ec⟩,⟨H,eH⟩,m⟩
    have pc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at ec; omega)
    refine ⟨H,r,c,pr,pc,?_,?_⟩
    · calc
        _ = (r*H)*c := by ring
        _ = q*c+c := by rw [← eH]; ring
        _ = _ := by rw [← ec]
    · rcases m with m | ⟨t,et⟩
      · right; rw [mul_comm, ← eH]; omega
      · left
        refine ⟨t,Nat.eq_of_mul_eq_mul_left pr ?_⟩
        rw [← eH, et]; ring
  · rintro ⟨H,b,c,pb,pc,e,m⟩
    have two : 1 ≤ H*b := by
      rcases Nat.eq_zero_or_pos (H*b) with z | z
      · rw [z] at e; omega
      · exact z
    refine ⟨H*b-1,b,pb,⟨c,?_⟩,⟨H,by rw [Nat.sub_add_cancel two, mul_comm]⟩,?_⟩
    · have : (H*b-1)*c + c = H*b*c := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel two]
      omega
    · rcases m with ⟨A,rfl⟩ | m
      · right; exact ⟨A,by rw [Nat.sub_add_cancel two]; ring⟩
      · left; omega

theorem Excess.solvable {n : ℕ} (hn : 0 < n) (x : Excess n) : Solvable n := by
  obtain ⟨H,b,c,pb,pc,e,m⟩ := excess_iff_cubic.mp x
  exact solvable_of_cubic hn pb pc e m

/-- The one-divisor test is the case 4 ∣ q. -/
theorem Test.excess {n : ℕ} (t : Test n) : Excess n := by
  obtain ⟨h,k,a,pa,e,m⟩ := test_iff_cubic.mp t
  have pk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at m)
  exact excess_iff_cubic.mpr ⟨h,k,a,pk,pa,e,Or.inr m⟩

/-- Optional: a number that is not a square and still fails. -/
theorem not_test_105 : ¬Test 105 := by
  have none : ∀ g < 53, ∀ k < 210, ¬(0 < g ∧ k ∣ 4*g+1 ∧ 4*g ∣ 105+k) := by decide +kernel
  rintro ⟨g,k,hg,hk,⟨a,ea⟩⟩
  have pk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have kle := Nat.le_of_dvd (by omega) hk
  have g52 : g < 53 := by
    rcases Nat.lt_or_ge a 2 with lt | ge
    · interval_cases a
      · omega
      · have d : k ∣ 106 := (Nat.dvd_add_right (dvd_refl k)).mp (by rw [show k+106 = 4*g+1 by omega]; exact hk)
        have := Nat.le_of_dvd (by norm_num) d
        omega
    · have := Nat.mul_le_mul_left (4*g) ge
      omega
  exact none g g52 k (by omega) ⟨hg,hk,a,ea⟩

end ErdosStraus.Nested
