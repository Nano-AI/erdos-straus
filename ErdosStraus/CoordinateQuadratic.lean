module

public import ErdosStraus.CoordinateShort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
All rational polynomial prescriptions of degree at most two and height
at most H give the same set of triples as three short searches. Only
one of the three denominators needs to fit a polynomial. Its coefficients
may be selected separately for each prime and each triple.
-/
public section
namespace ErdosStraus.Coordinate
variable {p x y z t u q H : ℕ}

/-- A single positive denominator w satisfies E w = F p² + C p + D.
The signed coefficients and the positive common denominator are bounded
individually. No condition is placed on the other two denominators. -/
@[expose] def Quadratic (p H w : ℕ) : Prop :=
  ∃ (E : ℕ) (F C D : ℤ), 0 < E ∧ E ≤ H ∧ F.natAbs ≤ H ∧ C.natAbs ≤ H ∧
    D.natAbs ≤ H ∧ (E : ℤ)*w = F*p^2 + C*p + D

theorem Short.quadratic (lo : 4 ≤ H) (h : Short p H x) : Quadratic p H x := by
  rcases h.simple lo with r | ⟨t,rfl,r⟩
  · obtain ⟨a⟩ := r
    exact ⟨a.E,0,a.C,a.D,a.denom,a.esmall,by omega,a.csmall,a.dsmall,by
      rw [zero_mul,zero_add,a.fit]⟩
  · obtain ⟨a⟩ := r
    refine ⟨a.E,a.C,a.D,0,a.denom,a.esmall,a.csmall,a.dsmall,by omega,?_⟩
    push_cast
    linear_combination (p : ℤ)*a.fit

/-- A genuine quadratic size forces x well above p. -/
private theorem quadratic_size {E : ℕ} {F C D : ℤ} (big : 300*H^5 < p)
    (e : E ≤ H) (f : 0 < F) (c : C.natAbs ≤ H) (d : D.natAbs ≤ H)
    (eq : (E : ℤ)*x = F*p^2+C*p+D) :
    p < x ∧ p^2 ≤ 2*H*x := by
  have hp := Rule.height_lt big
  have g : (p : ℤ)^2 ≤ (H : ℤ)*x+H*p+H := by
    have b : (p : ℤ)^2 ≤ F*p^2 := le_mul_of_one_le_left (by positivity) (by omega)
    have a : -(H : ℤ)*p ≤ C*p := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [neg_mul] at a
    have h : (E : ℤ)*x ≤ (H : ℤ)*x := by exact_mod_cast Nat.mul_le_mul_right x e
    omega
  have gn : p^2 ≤ H*x+H*p+H := by exact_mod_cast g
  have a : 2*(H*p+H) ≤ p^2 := by
    have u := Nat.le_mul_of_pos_right H (show 0 < p by omega)
    have v := Nat.mul_le_mul_right p (show 4*H ≤ p by omega)
    rw [mul_assoc] at v
    rw [pow_two]
    omega
  have b : p^2 ≤ 2*H*x := by rw [mul_assoc]; omega
  refine ⟨?_,b⟩
  by_contra! low
  have hi := Nat.mul_lt_mul_of_pos_right (show 2*H < p by omega) (show 0 < p by omega)
  have le := Nat.mul_le_mul_left (2*H) low
  rw [pow_two] at b
  omega

theorem quadratic_cases (hp : p.Prime) (big : 300*H^5 < p)
    (o : Occurs p x) (rule : Quadratic p H x) :
    Simple p H x ∨ (¬p ∣ x ∧ p < x ∧ p^2 ≤ 2*H*x) := by
  obtain ⟨E,F,C,D,he,be,bf,bc,bd,eq⟩ := rule
  have ht := Rule.height_lt big
  have cp : 0 < F*p+C := by
    by_contra! bad
    have a : (F*p+C)*p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg bad (by positivity)
    rw [show (F*(p : ℤ)+C)*p=F*p^2+C*p by ring] at a
    have g : (x : ℤ) ≤ (E : ℤ)*x := le_mul_of_one_le_left (by positivity) (by omega)
    have := o.lower hp.pos
    omega
  have fn : 0 ≤ F := by
    by_contra! bad
    have a := mul_le_mul_of_nonneg_right (show F ≤ -1 by omega) (show (0 : ℤ) ≤ p by omega)
    rw [neg_one_mul] at a
    omega
  by_cases z : F = 0
  · rw [z,zero_mul,zero_add] at eq cp
    have c : (C.toNat : ℤ) = C := by omega
    exact .inl (.inl ⟨⟨C.toNat,E,D,by omega,he,by omega,be,bd,by rw [c]; exact eq⟩⟩)
  have pos : 0 < F := by omega
  by_cases nx : p ∣ x
  · obtain ⟨t,rfl⟩ := nx
    push_cast at eq
    have div : (p : ℤ) ∣ D := by
      refine ⟨(E : ℤ)*t-F*p-C,?_⟩
      linear_combination -eq
    rw [Int.natCast_dvd] at div
    have zero : D = 0 := by
      by_contra bad
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr bad) div
      omega
    rw [zero,add_zero] at eq
    have g : (E : ℤ)*t = F*p+C := by
      apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
      linear_combination eq
    exact .inl (.inr ⟨t,rfl,⟨⟨F.toNat,E,C,by omega,he,by omega,be,bc,by
      rw [Int.toNat_of_nonneg fn]; exact g⟩⟩⟩)
  exact .inr ⟨nx,quadratic_size big be pos bc bd eq⟩

/-- A nonmultiple of quadratic size forces a small shift at its partner. -/
theorem large_shift (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (h : Represents p x y (p*t)) (nx : ¬p ∣ x) (px : p < x) (size : p^2 ≤ 2*H*x) :
    ∃ a : ℕ, 0 < a ∧ a ≤ H ∧ 4*y = p+a := by
  obtain ⟨q,hq,hs⟩ := h.shift_exists hp
  have qbig : 3*x < q := by omega
  have ny : ¬p ∣ y := by
    rintro ⟨u,rfl⟩
    rcases le_total u t with le | le
    · obtain ⟨s⟩ := Double.exists_of_rep hp h hs
      have := s.smaller le
      have := Nat.le_mul_of_pos_right q s.ht
      omega
    · obtain ⟨s⟩ := Double.exists_of_rep hp h.flip hs
      have := s.smaller le
      have := Nat.le_mul_of_pos_right q s.ht
      omega
  obtain ⟨s,sy,_⟩ := build_pair hp hm h.1 h.2.1 nx ny hs h.2.2.2
  obtain ⟨a,ha,ea⟩ := h.swap.shift_exists hp
  have cross := s.cross
  rw [sy] at cross
  have f : q*a = p^2+4*s.l := by
    apply Nat.add_left_cancel (n := q*p)
    calc
      _ = q*(p+a) := by ring
      _ = 4*(p*x+s.l) := by rw [← ea,← cross]; ring
      _ = _ := by rw [show 4*(p*x+s.l)=p*(4*x)+4*s.l by ring,hs]; ring
  have l : s.l ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ hq
    exact s.bound.trans (by
      rw [show 2*x^2=x*(2*x) by ring]
      exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨a,ha,?_,ea⟩
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    _ = _ := f
    _ ≤ 2*H*x+H*x := Nat.add_le_add size (Nat.mul_le_mul lo l)
    _ = 3*x*H := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ qbig.le

theorem large_short (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (h : Represents p x y (p*t)) (nx : ¬p ∣ x) (px : p < x) (size : p^2 ≤ 2*H*x) :
    Short p H y := .inl (large_shift hp hm lo h nx px size)

theorem quadratic_short (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (big : 300*H^5 < p) (h : Represents p x y z) (rule : Quadratic p H x) :
    AtOne (Short p H) x y z := by
  rcases quadratic_cases hp big h.occurs rule with early | ⟨nx,px,size⟩
  · exact simple_short hp hm big h early
  rcases (h.some_multiple hp hm).resolve_left nx with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact .inr (.inr (large_short hp hm lo h.flip nx px size))
  · exact .inr (.inl (large_short hp hm lo h nx px size))

/-- At height H the entire degree-at-most-two search, applied to any one
entry of an actual triple, is equivalent to the three short indices. -/
theorem quadratic_iff_short (hp : p.Prime) (hm : p%4 = 1) (lo : 4 ≤ H)
    (big : 300*H^5 < p) (h : Represents p x y z) :
    AtOne (Quadratic p H) x y z ↔ AtOne (Short p H) x y z := by
  constructor
  · rintro (hx|hy|hz)
    · exact quadratic_short hp hm lo big h hx
    · rcases quadratic_short hp hm lo big h.swap hy with a|b|c
      · exact .inr (.inl a)
      · exact .inl b
      · exact .inr (.inr c)
    · rcases quadratic_short hp hm lo big h.rotate.rotate hz with a|b|c
      · exact .inr (.inr a)
      · exact .inl b
      · exact .inr (.inl c)
  · rintro (hx|hy|hz)
    · exact .inl (hx.quadratic lo)
    · exact .inr (.inl (hy.quadratic lo))
    · exact .inr (.inr (hz.quadratic lo))

end ErdosStraus.Coordinate
