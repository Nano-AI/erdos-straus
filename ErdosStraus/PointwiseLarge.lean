module

public import ErdosStraus.PointwiseHeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The large-index region for the elementary square-root bound.
The strict bound z < m*a*q will rule out a zero linear form for any
two distinct pairs of indices in the same pattern with the same a.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n R : ℕ} {r : Row m n}

/-- The entries left after the five one-dimensional divisor estimates. -/
structure Large (R : ℕ) {r : Row m n} (i : Indices r) : Prop where
  size : 32*n ≤ m*R^2
  y : m*R < i.y
  z : m*R < i.z
  ac : R < r.a*r.c
  cd : R < r.c*r.d
  bc : R < r.b*r.c

namespace Large
variable {i : Indices r} (h : Large R i)
include h

theorem pos : 0 < R := by
  have p := (Nat.mul_pos (by decide : 0 < 32) r.den).trans_le h.size
  by_contra! t
  rw [Nat.eq_zero_of_le_zero t] at p
  simp at p

theorem va_le : i.v*r.a ≤ R := by
  have hn : 0 < r.n₁ := Nat.pos_of_mul_pos_right (show 0 < r.n₁*r.P₁ from r.part₁.symm ▸ r.den)
  have hv : i.v ≤ r.n₁ := (Nat.le_mul_of_pos_left _ r.upos).trans (Nat.le_of_dvd hn i.divides)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos r.num h.pos)
  calc
    _ = m*r.a*R*i.v := by ring
    _ ≤ m*r.a*(r.c*r.d)*i.v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.cd.le)
    _ = m*r.a*r.c*r.d*i.v := by ring
    _ ≤ 3*r.P₁*r.n₁ := Nat.mul_le_mul r.upper hv
    _ = 3*(r.n₁*r.P₁) := by ring
    _ = 3*n := by rw [r.part₁]
    _ ≤ 32*n := Nat.mul_le_mul_right _ (by decide)
    _ ≤ m*R^2 := h.size
    _ = _ := by ring

theorem a_le : r.a ≤ R := (Nat.le_mul_of_pos_left _ i.hv).trans h.va_le

theorem vc_le : 2*i.v*r.c ≤ R := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos r.num h.pos) (Nat.mul_pos r.num h.pos))
  calc
    _ ≤ i.y*i.z*(2*i.v*r.c) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h.y.le h.z.le)
    _ = 2*i.v*(r.c*i.y*i.z) := by ring
    _ ≤ 2*i.v*(4*n*r.a) := Nat.mul_le_mul_left _ i.cyz_le_global
    _ = 8*n*(i.v*r.a) := by ring
    _ ≤ 32*n*R := Nat.mul_le_mul (Nat.mul_le_mul_right n (by decide : 8 ≤ 32)) h.va_le
    _ ≤ m*R^2*R := Nat.mul_le_mul_right _ h.size
    _ ≤ m*(m*R^2*R) := Nat.le_mul_of_pos_left _ r.num
    _ = _ := by ring

theorem z_lt : i.z < m*r.a*r.q := by
  have l : 2*i.v < r.b := Nat.lt_of_mul_lt_mul_right (h.vc_le.trans_lt h.bc)
  apply Nat.lt_of_mul_lt_mul_left (a := r.b)
  calc
    _ ≤ 2*r.q*i.v*r.a := i.bz_le
    _ = 2*i.v*(r.a*r.q) := by ring
    _ < r.b*(r.a*r.q) := Nat.mul_lt_mul_of_pos_right l (Nat.mul_pos r.ha r.qpos)
    _ ≤ m*(r.b*(r.a*r.q)) := Nat.le_mul_of_pos_left _ r.num
    _ = _ := by ring

/-- This inequality will bound the product of the two normalized differences.
A factor two permits grouping only the y coordinate into powers of two. -/
theorem area : 8*(i.y*i.z) ≤ (m*r.a)^2*R := by
  apply Nat.le_of_mul_le_mul_right _ r.hc
  calc
    _ = 8*(r.c*i.y*i.z) := by ring
    _ ≤ 8*(4*n*r.a) := Nat.mul_le_mul_left _ i.cyz_le_global
    _ = 32*n*r.a := by ring
    _ ≤ m*R^2*r.a := Nat.mul_le_mul_right _ h.size
    _ = m*r.a*R*R := by ring
    _ ≤ m*r.a*R*(r.a*r.c) := Nat.mul_le_mul_left _ h.ac.le
    _ ≤ m*(m*r.a*R*(r.a*r.c)) := Nat.le_mul_of_pos_left _ r.num
    _ = _ := by ring

end Large
end ErdosStraus.Pointwise
