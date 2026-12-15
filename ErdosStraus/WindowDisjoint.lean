module

public import ErdosStraus.WindowPoint
public import ErdosStraus.Separation
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Disjoint

/-! A matching in the product graph and one split per index suffice.
No ordering between a large product denominator and a large split
denominator is needed. Their residues separate them. -/
public section
namespace ErdosStraus.Window
open Finset
variable {p s x Z T : ℕ}

@[expose] def Point.terms (t : Point p) : Finset ℕ := {t.x,t.y,p*t.k}

theorem Point.disjoint (t u : Point p) (hp : p.Prime)
    (tw : 16*t.d < p) (uw : 16*u.d < p)
    (h₁ : t.w*u.d < p) (h₂ : u.w*t.d < p) (hw : t.w ≠ u.w) (hv : t.v ≠ u.v) :
    Disjoint t.terms u.terms := by
  have nxx : t.x ≠ u.x := by
    intro e
    have := t.first
    have := u.first
    omega
  have nyy : t.y ≠ u.y := fun e => hw (t.middle_unique u h₁ h₂ e)
  have nzz : p*t.k ≠ p*u.k := by
    intro e
    have eq := Nat.eq_of_mul_eq_mul_left hp.pos e
    apply hv
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by have := t.last; have := u.last; omega)
  have nyz : t.y ≠ p*u.k := fun e => t.no_y hp ⟨u.k,e⟩
  have nzy : p*t.k ≠ u.y := fun e => u.no_y hp ⟨t.k,e.symm⟩
  have := t.x_lt
  have := u.x_lt
  have := t.p_lt_y tw
  have := u.p_lt_y uw
  have := (t.triple hp).2.2.1
  have := (u.triple hp).2.2.1
  rw [Finset.disjoint_left]
  simp only [terms,mem_insert,mem_singleton]
  omega

theorem Point.cross (t : Point p) (split : SplitPoint p s x Z)
    (hp : p.Prime) (large : 4*s^2 < p) (td : 16*t.d < p)
    (gap : (4*s-1)*t.w < p) :
    Disjoint t.terms ({x,p*s,p*Z} : Finset ℕ) := by
  obtain ⟨xp,ps,_,pz⟩ := split_point_ranges split le_rfl large
  have nx : ¬p ∣ x := Nat.not_dvd_of_pos_of_lt split.2.1 xp
  have no := t.no_y hp
  have ny₁ : t.y ≠ p*s := fun e => no ⟨s,e⟩
  have ny₂ : t.y ≠ p*Z := fun e => no ⟨Z,e⟩
  have t1 := t.triple hp
  have nx' := Nat.not_dvd_of_pos_of_lt t1.1 t.x_lt
  have nz₂ := incompatible_multiples hp nx' no nx t1.2.2.2.1 split.2.2.2.1
  have nz₁ : p*t.k ≠ p*s := by
    apply incompatible_multiples (m := 4) hp nx' no nx t1.2.2.2.1 (v := Z)
    rw [mul_right_comm (4*x),split.2.2.2.1,mul_comm (p*Z),add_right_comm _ (x*(p*Z))]
  obtain ⟨hs,_,_,_,d,m,_,ex,_⟩ := split
  have sep : t.x < x := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*(4*s-1))
    have h : 4*s-1+1 = 4*s := by omega
    calc
      _ = (4*s-1)*(p+t.w) := by rw [←t.first]; ring
      _ < (4*s-1)*p+p := by rw [mul_add]; omega
      _ = 4*(p*s) := by rw [← add_one_mul,h]; ring
      _ ≤ _ := by rw [mul_assoc 4 (4*s-1),ex]; omega
  have := t.p_lt_y td
  have := t1.2.2.1
  rw [Finset.disjoint_left]
  simp only [terms,mem_insert,mem_singleton]
  omega

theorem splits_disjoint {t y W : ℕ}
    (a : SplitPoint p t y W) (b : SplitPoint p s x Z)
    (ne : t ≠ s) (atMost : t ≤ T) (bs : s ≤ T) (big : 4*T^3 < p) :
    Disjoint ({y,p*t,p*W} : Finset ℕ) {x,p*s,p*Z} := by
  rw [Finset.disjoint_left]
  simp only [mem_insert,mem_singleton]
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨_,_,_,_,_,_,_,_⟩ := split_disjoint a b h bs big
    omega
  · obtain ⟨_,_,_,_,_,_,_,_⟩ := split_disjoint b a h atMost big
    omega

end ErdosStraus.Window
