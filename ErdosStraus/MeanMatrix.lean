module

public import ErdosStraus.MeanParameters
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integral pairs in the geometric part of the Type I mean argument.
No spectral or asymptotic estimate is needed for these identities.
-/
public section
namespace ErdosStraus.Mean
open Matrix

structure Point (d : ℤ) where
  n : ℤ
  e : ℤ
  f : ℤ
  fpos : 0 < f
  pair : e*f = 1+d*n^2

variable {p : ℕ}

def Row.point (r : Row 4 p) : Point r.d where
  n := 2*r.a
  e := r.e
  f := r.f
  fpos := by exact_mod_cast r.fpos
  pair := by
    rw [← Int.natCast_mul,r.pair]
    push_cast
    ring

theorem Row.sieved (r : Row 4 p) : 2*(r.c : ℤ)*r.d*r.point.n-r.point.f = p := by
  have h : (4:ℤ)*(r.a*r.c*(r.d : ℤ)) = (p : ℤ)+r.f := by exact_mod_cast r.first
  unfold point
  dsimp
  linear_combination h

namespace Point

variable {d : ℤ} (a b : Point d)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

@[expose] def alpha : Mat := !![d*a.n, -a.e; d*a.f, -(d*a.n)]

/-- The quotient of -αβ by d, written without division. -/
@[expose] def gamma : Mat :=
  !![a.e*b.f-d*a.n*b.n, a.n*b.e-a.e*b.n;
    d*(a.n*b.f-a.f*b.n), a.f*b.e-d*a.n*b.n]

theorem trace_zero : a.alpha.trace = 0 := by
  rw [alpha,trace_fin_two_of,add_neg_cancel]

theorem determinant : a.alpha.det = d := by
  rw [alpha,det_fin_two_of]
  linear_combination d * a.pair

theorem product : a.alpha*b.alpha = (-d) • a.gamma b := by
  rw [alpha,alpha,gamma,mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem self : a.gamma a = 1 := by
  rw [gamma,one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a.pair,mul_comm a.f a.e,mul_comm a.n a.f] <;> ring

theorem square : a.alpha*a.alpha = (-d) • (1 : Mat) := by rw [product,self]

theorem unimodular : (a.gamma b).det = 1 := by
  rw [gamma,det_fin_two_of]
  linear_combination (a.e*a.f-d*a.n^2) * b.pair + a.pair

theorem recover : a.alpha * a.gamma b = b.alpha := by
  rw [alpha,gamma,mul_fin_two,alpha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination d * b.n * a.pair
  · linear_combination -b.e * a.pair
  · linear_combination d * b.f * a.pair
  · linear_combination -d * b.n * a.pair

theorem inverse : a.gamma b * b.gamma a = 1 := by
  rw [gamma,gamma,mul_fin_two,one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (a.e*a.f-d*a.n^2) * b.pair + a.pair
  · ring
  · ring
  · linear_combination (a.e*a.f-d*a.n^2) * b.pair + a.pair

theorem reverse : a.alpha * a.gamma b = b.gamma a * a.alpha := by
  rw [recover,gamma,alpha,alpha,mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -d * b.n * a.pair
  · linear_combination b.e * a.pair
  · linear_combination -d * b.f * a.pair
  · linear_combination d * b.n * a.pair

theorem trace : (a.gamma b).trace = a.e*b.f + b.e*a.f - 2*d*a.n*b.n := by
  rw [gamma,trace_fin_two_of]; ring

/-- The exact gap above trace two, before dividing by f₁ f₂. -/
theorem gap : ((a.gamma b).trace-2)*(a.f*b.f) =
    (a.f-b.f)^2 + d*(a.n*b.f-b.n*a.f)^2 := by
  rw [trace]
  linear_combination b.f^2 * a.pair + a.f^2 * b.pair

theorem trace_ge_two (hd : 0 < d) : 2 ≤ (a.gamma b).trace := by
  have h := a.fpos
  have k := b.fpos
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos h k)
  rw [gap]
  positivity

theorem trace_eq_two (hd : 0 < d) : (a.gamma b).trace = 2 ↔ a = b := by
  constructor
  · intro ht
    have h := a.gap b
    rw [ht,sub_self,zero_mul] at h
    have hv := mul_nonneg hd.le (sq_nonneg (a.n*b.f-b.n*a.f))
    have hf : a.f = b.f := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (a.f-b.f)] : (a.f-b.f)^2 = 0))
    rw [hf,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    have hn : a.n = b.n := mul_right_cancel₀ b.fpos.ne'
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left hd.ne')))
    have he : a.e = b.e := by
      apply mul_right_cancel₀ b.fpos.ne'
      rw [b.pair,←hf,a.pair,hn]
    cases a
    cases b
    simp_all only
  · rintro rfl
    rw [self,trace_fin_two]
    simp

theorem trace_gap (hd : 0 < d) (diff : a ≠ b) : 3 ≤ (a.gamma b).trace := by
  have lo := a.trace_ge_two b hd
  have ne := mt (a.trace_eq_two b hd).mp diff
  omega

end Point
end ErdosStraus.Mean
