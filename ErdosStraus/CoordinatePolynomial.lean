module

public import ErdosStraus.CoordinateDigits
public import ErdosStraus.CoordinateExamples
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
The obstruction for a genuine polynomial, with arbitrary degree and
arbitrary coefficients in degrees at least three. Only the common
denominator and three low terms enter the hypothesis.
-/
public section
namespace ErdosStraus.Coordinate
open Polynomial
variable {p H w E : ℕ}

private theorem peel (f : Polynomial ℤ) (z : ℤ) :
    f.eval z = (divX f).eval z*z + f.coeff 0 := by
  have h := congrArg (fun g : Polynomial ℤ => g.eval z) (divX_mul_X_add f)
  simpa only [eval_add,eval_mul,eval_X,eval_C] using h.symm

theorem polynomial_three (f : Polynomial ℤ) (he : 0 < E) (be : E ≤ H)
    (small : ∀ i : ℕ, i < 3 → (f.coeff i).natAbs ≤ H)
    (fit : (E : ℤ)*w = f.eval (p : ℤ)) : ThreeTerms p H w := by
  refine ⟨E,(divX (divX (divX f))).eval (p : ℤ),f.coeff 2,f.coeff 1,f.coeff 0,he,be,
    small _ (by decide),small _ (by decide),small _ (by decide),?_⟩
  rw [fit,peel f,peel (divX f),peel (divX (divX f))]
  simp only [coeff_divX]
  ring

/-- Bounded higher terms and a degree bound are both unnecessary. -/
theorem polynomial_outer (hp : p.Prime) (hm : p%4 = 1) (res : Residues p H)
    (lo : 4 ≤ H) (hi : H ≤ 11) (big : 300*H^5 < p) (o : Occurs p w)
    (f : Polynomial ℤ) (he : 0 < E) (be : E ≤ H)
    (small : ∀ i : ℕ, i < 3 → (f.coeff i).natAbs ≤ H)
    (fit : (E : ℤ)*w = f.eval (p : ℤ)) : Outer p H w :=
  (three_iff_outer hp hm res lo hi big o).mp (polynomial_three f he be small fit)

namespace Examples

theorem no_three_terms (o : Occurs P w) : ¬ ThreeTerms P 11 w := by
  have res : Residues P 11 := fun a pos le => least_nonresidue.1 a pos (by omega)
  intro h
  have outer := (three_iff_outer obstruction.1 (by decide) res (by decide) (by decide)
    (by decide) o).mp h
  exact obstruction.2.2.2.2 w o (outer.short.quadratic (by decide))

/-- This exclusion covers every entry in every solution, including
repeated or unordered ones. -/
theorem no_polynomial (o : Occurs P w) (f : Polynomial ℤ)
    (he : 0 < E) (be : E ≤ 11) (small : ∀ i : ℕ, i < 3 → (f.coeff i).natAbs ≤ 11) :
    (E : ℤ)*w ≠ f.eval (P : ℤ) :=
  fun fit => no_three_terms o (polynomial_three f he be small fit)

theorem all_degrees :
    Nat.Prime P ∧ P%840 = 1 ∧ Solvable P ∧
      ∀ w : ℕ, Occurs P w → ∀ (f : Polynomial ℤ) (E : ℕ), 0 < E → E ≤ 11 →
        (∀ i : ℕ, i < 3 → (f.coeff i).natAbs ≤ 11) → (E : ℤ)*w ≠ f.eval (P : ℤ) :=
  ⟨obstruction.1,obstruction.2.1,obstruction.2.2.2.1.occurs.solvable,
    fun _ o f _ => no_polynomial o f⟩

end Examples
end ErdosStraus.Coordinate
