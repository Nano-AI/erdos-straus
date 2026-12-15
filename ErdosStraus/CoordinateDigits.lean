module

public import ErdosStraus.CoordinateCubic
public import ErdosStraus.CoordinateDoubleBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The coefficient of the entire tail above the quadratic term can be
arbitrary, including negative. The possible denominators of the slope
in a genuinely new representation must be at least three.
-/
public section
namespace ErdosStraus.Coordinate
variable {p H w E v T x y : ℕ} {A B C D : ℤ}

/-- A congruence modulo p³ with a small denominator and three small
signed coefficients. Nothing is required of A. -/
@[expose] def ThreeTerms (p H w : ℕ) : Prop :=
  ∃ (E : ℕ) (A B C D : ℤ), 0 < E ∧ E ≤ H ∧ B.natAbs ≤ H ∧ C.natAbs ≤ H ∧
    D.natAbs ≤ H ∧ (E : ℤ)*w = A*p^3+B*p^2+C*p+D

theorem Quadratic.three (e : Quadratic p H w) : ThreeTerms p H w := by
  obtain ⟨E,B,C,D,he,be,b,c,d,f⟩ := e
  exact ⟨E,0,B,C,D,he,be,b,c,d,by simpa⟩

private theorem large_tail (hp : 6*H < p) (hw : 0 < w) (he : 0 < E) (be : E ≤ H)
    (a : A ≠ 0) (b : B.natAbs ≤ H) (c : C.natAbs ≤ H) (d : D.natAbs ≤ H)
    (fit : (E : ℤ)*w = A*p^3+B*p^2+C*p+D) : 1 ≤ A ∧ p^3 ≤ 2*H*w := by
  have h : 0 < p := by omega
  have p2 : (p : ℤ) ≤ (p : ℤ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) p
  have lo : -(3*(H : ℤ)*p^2) ≤ B*p^2+C*p+D := by
    nlinarith only [
      mul_le_mul_of_nonneg_right (by omega : -(H : ℤ) ≤ B) (sq_nonneg (p : ℤ)),
      mul_le_mul_of_nonneg_right (by omega : -(H : ℤ) ≤ C) (Int.natCast_nonneg p),
      show -(H : ℤ) ≤ D by omega,
      mul_le_mul_of_nonneg_left p2 (Int.natCast_nonneg H),
      le_mul_of_one_le_right (Int.natCast_nonneg H) (show (1 : ℤ) ≤ p by omega)]
  have hi : B*p^2+C*p+D ≤ 3*(H : ℤ)*p^2 := by
    nlinarith only [
      mul_le_mul_of_nonneg_right (by omega : B ≤ (H : ℤ)) (sq_nonneg (p : ℤ)),
      mul_le_mul_of_nonneg_right (by omega : C ≤ (H : ℤ)) (Int.natCast_nonneg p),
      show D ≤ (H : ℤ) by omega,
      mul_le_mul_of_nonneg_left p2 (Int.natCast_nonneg H),
      le_mul_of_one_le_right (Int.natCast_nonneg H) (show (1 : ℤ) ≤ p by omega)]
  have gap : 6*(H : ℤ)*p^2 < (p : ℤ)^3 := by
    rw [pow_succ' (p : ℤ) 2]
    exact mul_lt_mul_of_pos_right (by omega) (by positivity)
  have pos : 1 ≤ A := by
    by_contra! non
    have l := mul_le_mul_of_nonneg_right (by omega : A ≤ -1) (show 0 ≤ (p : ℤ)^3 by positivity)
    nlinarith only [l,gap,hi,fit,show (0 : ℤ) < E*w by positivity,show 0 < (p : ℤ)^3 by positivity]
  refine ⟨pos,?_⟩
  have size : (p : ℤ)^3 ≤ 2*H*w := by
    nlinarith only [lo,fit,gap,le_mul_of_one_le_left (show (0 : ℤ) ≤ p^3 by positivity) pos,
      mul_le_mul_of_nonneg_right (by omega : (E : ℤ) ≤ H) (Int.natCast_nonneg w)]
  exact_mod_cast size

private theorem zero_of_dvd {t : ℤ} (d : (p : ℤ) ∣ t) (b : t.natAbs < p) : t = 0 := by
  rw [Int.natCast_dvd] at d
  by_contra bad
  exact b.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr bad) d)

/-- Two successive divisions by p identify the slope exactly. -/
theorem recover_digits (hp : 6*H < p) (be : E ≤ H) (c : C.natAbs ≤ H) (d : D.natAbs ≤ H)
    (vt : 4*T = p*v+1)
    (fit : (E : ℤ)*↑(p*T : ℕ) = A*p^3+B*p^2+C*p+D) :
    D = 0 ∧ 4*C = E ∧ C*v = A*p+B := by
  push_cast at fit
  have nz : (p : ℤ) ≠ 0 := by omega
  have dz : D = 0 := zero_of_dvd (p := p)
    ⟨(E : ℤ)*T-A*p^2-B*p-C,by linear_combination -fit⟩ (by omega)
  rw [dz,add_zero] at fit
  have step : (E : ℤ)*T = A*p^2+B*p+C := by
    apply mul_left_cancel₀ nz
    linear_combination fit
  have rel : 4*(T : ℤ) = p*(v : ℤ)+1 := by exact_mod_cast vt
  have e : 4*C - E = 0 := zero_of_dvd (p := p)
    ⟨(E : ℤ)*v-4*A*p-4*B,by linear_combination (E : ℤ)*rel - 4*step⟩ (by omega)
  refine ⟨dz,sub_eq_zero.mp e,?_⟩
  apply mul_left_cancel₀ nz
  linear_combination step - C*rel + (T : ℤ)*e

theorem tail_slope (hp : p.Prime) (hm : p%4 = 1) (res : Residues p H)
    (lo : 4 ≤ H) (big : 6*H < p) (o : Occurs p w)
    (he : 0 < E) (be : E ≤ H) (a : A ≠ 0) (b : B.natAbs ≤ H)
    (c : C.natAbs ≤ H) (d : D.natAbs ≤ H)
    (fit : (E : ℤ)*w = A*p^3+B*p^2+C*p+D) :
    D = 0 ∧ E = 4*C ∧ 3 ≤ C ∧ 1 ≤ A ∧ ∃ T v : ℕ,
      w = p*T ∧ 4*T = p*v+1 ∧ C*v = A*p+B := by
  obtain ⟨pa,size⟩ := large_tail big o.1 he be a b c d fit
  obtain ⟨hw,x,y,hx,hy,eq⟩ := o
  have h : Represents p w x y := ⟨hw,hx,hy,eq⟩
  have mult : p ∣ w := by
    by_contra nx
    have off : D ≠ 0 := by
      intro z
      have dv : (p : ℤ) ∣ E*(w : ℤ) := ⟨A*p^2+B*p+C,by rw [fit,z]; ring⟩
      have e := (hp.dvd_mul.mp (by exact_mod_cast dv : p ∣ E*w)).resolve_right nx
      have := Nat.le_of_dvd he e
      omega
    have pos := res.positive (K := A*p^2+B*p+C) hm he be off (by omega)
      (x := w) (by rw [fit]; ring)
    have low : p^2 ≤ 2*H*w := (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)).trans size
    have large : p < w := by
      by_contra! le
      have t := Nat.mul_lt_mul_of_pos_right (show 2*H < p by omega) hp.pos
      rw [pow_two] at low
      have := Nat.mul_le_mul_left (2*H) le
      omega
    rcases (h.some_multiple hp hm).resolve_left nx with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact res.no_large hp hm lo h.flip nx pos large low
    · exact res.no_large hp hm lo h nx pos large low
  obtain ⟨T,rfl⟩ := mult
  have high : p^2 ≤ 2*H*T := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← pow_succ',mul_left_comm]
    exact size
  obtain ⟨nx,ny⟩ := no_two_large hp hm res h.rotate high
  obtain ⟨v,_,vt,_⟩ := largest_shift hp nx ny (Nat.pos_of_mul_pos_left hw) h.rotate.2.2.2
  obtain ⟨zero,coef,line⟩ := recover_digits big be c d vt fit
  have lb : 3 ≤ C := by
    by_contra! bad
    apply no_small_slope (C := C.toNat) hp hm res lo h.rotate nx ny vt
      (by omega) (by omega) pa b
    rwa [Int.toNat_of_nonneg (by omega)]
  exact ⟨zero,coef.symm,lb,pa,T,v,rfl,vt,line⟩

/-- At height through eleven, even an arbitrary tail above degree two
cannot provide any new marked entry. -/
theorem three_iff_outer (hp : p.Prime) (hm : p%4 = 1) (res : Residues p H)
    (lo : 4 ≤ H) (hi : H ≤ 11) (big : 300*H^5 < p) (o : Occurs p w) :
    ThreeTerms p H w ↔ Outer p H w := by
  refine ⟨?_,fun e => (e.short.quadratic lo).three⟩
  rintro ⟨E,A,B,C,D,he,be,b,c,d,fit⟩
  by_cases z : A = 0
  · exact (res.quadratic_iff_outer hp hm lo big o).mp
      ⟨E,B,C,D,he,be,b,c,d,by simpa [z] using fit⟩
  have lt := Rule.height_lt big
  obtain ⟨_,coef,lb,_⟩ := tail_slope hp hm res lo (by omega) o he be z b c d fit
  omega

end ErdosStraus.Coordinate
