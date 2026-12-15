module

public import ErdosStraus.SplitClasses
import Mathlib.Data.Nat.ModEq

/-! Distinct small Type II indices produce triples with no common denominator. -/
public section
namespace ErdosStraus

/-- The first and last coordinates of a split at index t. The actual
denominators are x, p*t, p*Z. -/
@[expose] def SplitPoint (p t x Z : ℕ) : Prop :=
  0 < t ∧ 0 < x ∧ 0 < Z ∧
    4*x*(p*t)*(p*Z) = p*((p*t)*(p*Z)+x*(p*Z)+x*(p*t)) ∧
    ∃ d m : ℕ, d*m = t^2 ∧ (4*t-1)*x = p*t+d ∧ (4*t-1)*Z = p*m+t

theorem point_of_split {p t : ℕ} (hp : 0 < p) (ht : 0 < t) (hit : SplitHit p t) :
    ∃ x Z, SplitPoint p t x Z := by
  obtain ⟨x,Z,d,m,hx,hz,prod,ex,ez,eq⟩ := split_values hp ht hit
  exact ⟨x,Z,ht,hx,hz,eq,d,m,prod,ex,ez⟩

/-- All three types of denominator occupy disjoint ranges simultaneously. -/
theorem split_point_ranges {p t T x Z : ℕ} (pt : SplitPoint p t x Z)
    (le : t ≤ T) (big : 4*T^2 < p) : x < p ∧ p ≤ p*t ∧ p*t ≤ p*T ∧ p*T < p*Z := by
  obtain ⟨ht,_,_,_,d,m,prod,ex,ez⟩ := pt
  have hp : 0 < p := by omega
  have de : d ≤ T^2 := (Nat.le_of_dvd (by positivity : 0 < t^2)
    (show d ∣ t^2 from ⟨m,prod.symm⟩)).trans (Nat.pow_le_pow_left le _)
  have hm := Nat.pos_of_mul_pos_left (show 0 < d*m by rw [prod]; positivity)
  have mp : p ≤ p*m := Nat.le_mul_of_pos_right _ hm
  have tp : p ≤ p*t := Nat.le_mul_of_pos_right _ ht
  refine ⟨?_,tp,Nat.mul_le_mul_left _ le,Nat.mul_lt_mul_of_pos_left ?_ hp⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := 4*t-1)
    have a := Nat.mul_le_mul_left p (show 2*t ≤ 4*t-1 by omega)
    rw [mul_left_comm p 2,mul_comm p (4*t-1)] at a
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := 4*t-1)
    have a := Nat.mul_le_mul_right T (show 4*t-1 ≤ 4*T by omega)
    rw [mul_assoc 4 T T,← pow_two] at a
    omega

private theorem cross {s t : ℕ} (ht : 0 < t) (hs : 0 < s) :
    (4*s-1)*t+t = (4*t-1)*s+s := by
  rw [← add_one_mul,← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ 4*s),
    Nat.sub_add_cancel (by omega : 1 ≤ 4*t)]
  ring

/-- For a common last denominator p*Z the two indices coincide modulo p. -/
theorem split_last_injective {p s t x y Z : ℕ} (tx : SplitPoint p t x Z)
    (sy : SplitPoint p s y Z) (lt : t < p) (ls : s < p) : t = s := by
  obtain ⟨ht,_,_,_,_,m,_,_,zt⟩ := tx
  obtain ⟨hs,_,_,_,_,n,_,_,zs⟩ := sy
  have a : (4*t-1)*Z ≡ t [MOD p] := by
    rw [zt]; simp [Nat.ModEq,Nat.add_mod]
  have b : (4*s-1)*Z ≡ s [MOD p] := by
    rw [zs]; simp [Nat.ModEq,Nat.add_mod]
  have e := (a.mul_left (4*s-1)).symm
  rw [mul_left_comm (4*s-1) (4*t-1)] at e
  have eq := ((e.trans (b.mul_left (4*t-1))).symm.add_right t)
  rw [cross ht hs] at eq
  have rem := Nat.ModEq.add_left_cancel' ((4*t-1)*s) eq
  rwa [Nat.ModEq,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt ls] at rem

/-- The first denominator strictly decreases as the index increases
below the cubic threshold. -/
theorem split_first_decreases {p s t x y Z W : ℕ} (tx : SplitPoint p t x Z)
    (sy : SplitPoint p s y W) (lt : t < s) (big : 4*s^3 < p) : y < x := by
  obtain ⟨ht,_,_,_,d,_,_,xt,_⟩ := tx
  obtain ⟨hs,_,_,_,e,m,prod,ys,_⟩ := sy
  have small := Nat.le_of_dvd (by positivity : 0 < s^2) (show e ∣ s^2 from ⟨m,prod.symm⟩)
  have loss : (4*t-1)*e < p := by
    apply lt_of_le_of_lt (Nat.mul_le_mul (show 4*t-1 ≤ 4*s by omega) small)
    rwa [show 4*s*s^2 = 4*s^3 by ring]
  have gain := Nat.mul_le_mul_left p (show t+1 ≤ s from lt)
  rw [mul_add,mul_one] at gain
  have bal := congrArg (fun w => p*w) (cross ht hs)
  rw [mul_add,mul_add,mul_left_comm p (4*s-1),mul_left_comm p (4*t-1)] at bal
  apply Nat.lt_of_mul_lt_mul_left (a := 4*s-1)
  apply Nat.lt_of_mul_lt_mul_left (a := 4*t-1)
  rw [ys,mul_left_comm (4*t-1) (4*s-1),xt,mul_add,mul_add]
  omega

/-- If p > 4T³, no two splits at different indices through T share
a denominator, even across positions in the ordered triples. -/
theorem split_disjoint {p s t x y Z W T : ℕ} (tx : SplitPoint p t x Z)
    (sy : SplitPoint p s y W) (lt : t < s) (le : s ≤ T) (big : 4*T^3 < p) :
    y < x ∧ x < p ∧ p ≤ p*t ∧ p*t < p*s ∧ p*s ≤ p*T ∧
      p*T < p*Z ∧ p*T < p*W ∧ p*Z ≠ p*W := by
  have pos := sy.1
  have tp : 0 < T := by omega
  have hp : 0 < p := by omega
  have quad : 4*T^2 < p := lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right tp (by decide : 2 ≤ 3))) big
  have Tp : T < p := by
    have : T ≤ T^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ tp
    omega
  obtain ⟨xp,pt,_,pz⟩ := split_point_ranges tx (lt.le.trans le) quad
  obtain ⟨_,_,st,pw⟩ := split_point_ranges sy le quad
  have dec := split_first_decreases tx sy lt
    (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left le _)) big)
  refine ⟨dec,xp,pt,Nat.mul_lt_mul_of_pos_left lt hp,st,pz,pw,?_⟩
  intro e
  have h := Nat.eq_of_mul_eq_mul_left hp e
  subst W
  exact lt.ne (split_last_injective tx sy (by omega) (by omega))

end ErdosStraus
