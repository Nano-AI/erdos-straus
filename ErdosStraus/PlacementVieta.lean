module

public import ErdosStraus.Placement
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
Suppose h,k are divisors of b+c and hk = 1 + Lbc. For L at least two,
the two divisors must coincide and be 1 or -1 modulo L. This uses no
coprimality hypotheses on b,c and no primality assumptions.
-/
public section
namespace ErdosStraus.Placement
variable {b c h k L : ℕ}

private theorem partner (hb : 0 < b) (le : b ≤ c) (hl : 2 ≤ L)
    (rel : h*k = 1+L*b*c) (dh : h ∣ b+c) :
    ∃ t, 0 < t ∧ t < k ∧ h*t+1 = L*b*b ∧ L ∣ k+t := by
  obtain ⟨a,ha⟩ := dh
  have hh := Nat.pos_of_mul_pos_right (by rw [rel]; omega : 0 < h*k)
  have big : 1 < L*b*b :=
    (hl.trans (Nat.le_mul_of_pos_right L hb)).trans (Nat.le_mul_of_pos_right _ hb)
  have step : h*k + L*b*b = h*(L*b*a) + 1 := by
    rw [rel,show h*(L*b*a) = L*b*(h*a) by ring,← ha]; ring
  have lt : k < L*b*a := lt_of_mul_lt_mul_left' (a := h) (by omega)
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le lt.le
  rw [et,mul_add] at step
  refine ⟨t,by omega,?_,by omega,⟨b*a,by rw [← et,mul_assoc]⟩⟩
  apply lt_of_mul_lt_mul_left' (a := h)
  have := Nat.mul_le_mul_left (L*b) le
  omega

/-- Descend on both divisors, keeping the smaller argument b fixed.
The next c is allowed to be zero, which gives the terminal pair (1,1). -/
private theorem descend (hb : 0 < b) (le : b ≤ c) (hl : 2 ≤ L)
    (rel : h*k = 1+L*b*c) (dh : h ∣ b+c) (dk : k ∣ b+c) :
    ∃ d u v, 0 < u ∧ u < h ∧ u ∣ b+d ∧ v ∣ b+d ∧ u*v = 1+L*b*d ∧
      u*k = h*v ∧ L ∣ h+u := by
  obtain ⟨v,pv,_,ev,_⟩ := partner hb le hl rel dh
  obtain ⟨u,pu,lt,eu,du⟩ := partner hb le hl (by rw [mul_comm k,rel]) dk
  have eq : u*k = h*v := by rw [mul_comm u k]; omega
  obtain ⟨a,ha⟩ := dh
  obtain ⟨z,hz⟩ := dk
  have pk := Nat.pos_of_mul_pos_left (by rw [rel]; omega : 0 < h*k)
  have ph := Nat.pos_of_mul_pos_right (by rw [rel]; omega : 0 < h*k)
  have step : k+v = L*b*a := by
    apply Nat.eq_of_mul_eq_mul_left ph
    rw [mul_add,rel,show h*(L*b*a) = L*b*(h*a) by ring,← ha,mul_add]
    omega
  have prod : u*v+L*b*b = 1+L*b*(u*a) := by
    calc
      _ = 1+u*(k+v) := by rw [mul_add,eq]; omega
      _ = _ := by rw [step]; ring
  have cmp : b ≤ u*a := by
    have uv := Nat.mul_pos pu pv
    exact Nat.le_of_mul_le_mul_left (by omega : L*b*b ≤ L*b*(u*a)) (by positivity)
  obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le cmp
  have ed' : b+d = v*z := by
    apply Nat.eq_of_mul_eq_mul_right pk
    calc
      _ = (u*k)*a := by rw [← ed]; ring
      _ = v*(h*a) := by rw [eq]; ring
      _ = _ := by rw [← ha,hz]; ring
  rw [ed,mul_add] at prod
  exact ⟨d,u,v,pu,lt,⟨a,ed.symm⟩,⟨z,ed'⟩,by omega,eq,du⟩

private theorem next_sign {u : ℕ} (du : L ∣ h+u)
    (sign : u ≡ 1 [MOD L] ∨ L ∣ u+1) : h ≡ 1 [MOD L] ∨ L ∣ h+1 := by
  rcases sign with pos | neg
  · exact Or.inr (((pos.add_left h).dvd_iff (dvd_refl _)).mp du)
  · rw [add_comm] at neg
    exact Or.inl (Nat.ModEq.add_right_cancel' u
      (du.modEq_zero_nat.trans neg.modEq_zero_nat.symm))

theorem joint_divisors (hl : 2 ≤ L) (rel : h*k = 1+L*b*c)
    (dh : h ∣ b+c) (dk : k ∣ b+c) :
    h = k ∧ (h ≡ 1 [MOD L] ∨ L ∣ h+1) := by
  induction h using Nat.strong_induction_on generalizing k b c with
  | ind h ih =>
    by_cases one : h*k = 1
    · obtain ⟨rfl,rfl⟩ : h = 1 ∧ k = 1 := by simpa using one
      exact ⟨rfl,Or.inl (Nat.ModEq.refl _)⟩
    have bp : 0 < b := Nat.pos_of_ne_zero (fun z => one (by rw [rel,z]; simp))
    have cp : 0 < c := Nat.pos_of_ne_zero (fun z => one (by rw [rel,z]; simp))
    have step (i j : ℕ) (lo : 0 < i) (le : i ≤ j) (e : h*k = 1+L*i*j)
        (x : h ∣ i+j) (y : k ∣ i+j) :
        h = k ∧ (h ≡ 1 [MOD L] ∨ L ∣ h+1) := by
      obtain ⟨d,u,v,pu,lt,ui,vi,ev,uv,dv⟩ := descend lo le hl e x y
      obtain ⟨rfl,s⟩ := ih u lt ev ui vi
      refine ⟨Nat.eq_of_mul_eq_mul_left pu ?_,next_sign dv s⟩
      rw [uv,mul_comm]
    rcases le_total b c with le | le
    · exact step b c bp le rel dh dk
    · rw [add_comm] at dh dk
      exact step c b cp le (by rw [mul_right_comm L,← rel]) dh dk

end ErdosStraus.Placement
