module

public import ErdosStraus.CoordinateSixteen
import Mathlib.Tactic.LinearCombination

/-!
A congruence with three small coefficients first occurs at height sixteen
for each of the two marked entries below. Neither has a quadratic formula
at that height. This concerns the marked entry, not all other entries of
the solution or the universal validity of heights twelve through fifteen.
-/
public section
namespace ErdosStraus.Coordinate.Sixteen
variable {p w E : ℕ} {A B C D : ℤ}

private theorem digit {x t : ℤ} (small : x.natAbs < p) (e : t*p+x = 0) :
    x = 0 ∧ t = 0 := by
  have d : (p : ℤ) ∣ x := ⟨-t,by linear_combination e⟩
  have z : x = 0 := by
    rw [Int.natCast_dvd] at d
    by_contra ne
    exact small.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) d)
  rw [z,add_zero] at e
  exact ⟨z,(mul_eq_zero.mp e).resolve_right (by omega)⟩

/-- The entire list of coefficients is forced, including the unrestricted
coefficient of p³. -/
theorem forced (hp : 512 < p)
    (shape : 12*(w : ℤ) = 5*p^3+16*p^2+3*p)
    (he : 0 < E) (ee : E ≤ 16) (bb : B.natAbs ≤ 16) (cc : C.natAbs ≤ 16) (dd : D.natAbs ≤ 16)
    (eq : (E : ℤ)*w = A*p^3+B*p^2+C*p+D) :
    E = 12 ∧ A = 5 ∧ B = 16 ∧ C = 3 ∧ D = 0 := by
  have e : (((12*A-5*E)*p + (12*B-16*E))*p + (12*C-3*E))*p + 12*D = 0 := by
    linear_combination (E : ℤ)*shape - 12*eq
  obtain ⟨dz,e'⟩ := digit (p := p) (x := 12*D) (by omega) e
  obtain ⟨cz,e''⟩ := digit (p := p) (x := 12*C-3*E) (by omega) e'
  obtain ⟨bz,az⟩ := digit (p := p) (x := 12*B-16*E) (by omega) e''
  omega

@[expose] def Beyond (p w : ℕ) : Prop :=
  p.Prime ∧ p%4 = 1 ∧ 300*16^5 < p ∧ Residues p 16 ∧ Occurs p w ∧
    ThreeTerms p 16 w ∧ ¬ThreeTerms p 15 w ∧ ¬Quadratic p 16 w ∧ ¬Outer p 16 w

private theorem beyond (hp : p.Prime) (hm : p%4 = 1) (big : 300*16^5 < p)
    (res : Residues p 16) (o : Occurs p w) (shape : 12*(w : ℤ) = 5*p^3+16*p^2+3*p) :
    Beyond p w := by
  have large : 512 < p := by omega
  have nq : ¬Quadratic p 16 w := by
    rintro ⟨E,B,C,D,h,e,b,c,d,eq⟩
    have z := forced (A := 0) large shape h e b c d (by simpa only [zero_mul,zero_add] using eq)
    omega
  refine ⟨hp,hm,big,res,o,
    ⟨12,5,16,3,0,by decide,by decide,by decide,by decide,by decide,?_⟩,?_,nq,
    fun h => nq (h.short.quadratic (by decide))⟩
  · simpa using shape
  · rintro ⟨E,A,B,C,D,h,e,b,c,d,eq⟩
    have z := forced large shape h (by omega) (by omega) (by omega) (by omega) eq
    omega

abbrev W : ℕ := 40271825914652679553717951397033719043802

/-- The quadratic family, with t = 757397. -/
theorem integral :
    P%840 = 1 ∧ Represents P W 11473014915738 173792518616685809199 ∧ Beyond P W := by
  have o : Represents P W 11473014915738 173792518616685809199 := by
    unfold Represents P W
    decide +kernel
  refine ⟨by decide,o,beyond primes.1 (by decide) (by decide) ?_ o.occurs ?_⟩
  · exact fun i hi lt => (least_nonresidues.1 i hi (by omega)).1
  · unfold P W
    decide +kernel

abbrev G : ℕ := 350874488621
abbrev U : ℕ := 149696669749081878358467546816085306184094750097241
abbrev V : ℕ := 350164949642872769682404621676252227439698946917233665482872646

/-- The quintic example. Its two p-free factors are coprime, the
recurrence coefficient 20G/3 is nonintegral and the same height is needed. -/
theorem nonintegral :
    R%840 = 169 ∧ U.Coprime V ∧ ¬3 ∣ 20*G ∧
      4*G*U*V = R*(U+V)+1 ∧ Represents R (R*G*U*V) (G*U) (G*V) ∧ Beyond R (R*G*U*V) := by
  have o : Represents R (R*G*U*V) (G*U) (G*V) := by
    unfold Represents R G U V
    decide +kernel
  refine ⟨by decide,?_,by decide,by decide,o,beyond primes.2 (by decide) (by decide) ?_
    o.occurs ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    decide +kernel
  · exact fun i hi lt => (least_nonresidues.1 i hi (by omega)).2
  · unfold R G U V
    decide +kernel

end ErdosStraus.Coordinate.Sixteen
