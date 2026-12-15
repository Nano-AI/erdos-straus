module

public import ErdosStraus.CoordinateExact
public import ErdosStraus.CoordinateVieta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
When the slope has denominator C, the integral descent applies whenever
C divides 4L, with L = 4xy - p(x+y). The leading coefficient A has no
upper bound in the descent. Only the constant B and C are small.
-/
public section
namespace ErdosStraus.Coordinate
open scoped NumberTheorySymbols
variable {H p L x y v q T c g r : ℕ} {A B : ℤ}

/-- Data left by a representation with a single p-multiple pT and
4T=pv+1. We retain all divisibility in L. -/
structure Residual (p v : ℕ) where
  x : ℕ
  y : ℕ
  L : ℕ
  xpos : 0 < x
  order : x ≤ y
  lpos : 0 < L
  square : L ∣ x^2
  sign : J((L : ℤ) | p) = -1
  sum : x+y = L*v
  product : 4*x*y = L*(p*v+1)

theorem residual_of_rep (hp : p.Prime) (hm : p%4 = 1) (ord : x ≤ y)
    (h : Represents p x y (p*T)) (nx : ¬p ∣ x) (ny : ¬p ∣ y)
    (vt : 4*T = p*v+1) : Nonempty (Residual p v) := by
  obtain ⟨q,_,hs⟩ := h.shift_exists hp
  obtain ⟨s,sy,st⟩ := build_pair hp hm h.1 h.2.1 nx ny hs h.2.2.2
  have eq := s.product
  rw [sy,st] at eq
  have cross := s.cross
  rw [sy] at cross
  have prod : 4*x*y = s.l*(p*v+1) := by rw [← vt, mul_left_comm s.l,eq,mul_assoc]
  refine ⟨⟨x,y,s.l,h.1,ord,s.pos,s.div,s.sign,?_,prod⟩⟩
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  have g : 4*x*y = p*(x+y)+s.l := by rw [hs,add_mul,cross]; ring
  rw [g, mul_add s.l, mul_one, mul_left_comm s.l] at prod
  exact Nat.add_right_cancel prod

theorem Residues.square_gap (res : Residues p H) (lp : 0 < L)
    (neg : J((L : ℤ) | p) = -1) :
    4*(H : ℤ) < L ∧ ∀ w : ℤ, w ≠ 0 → (L : ℤ) ∣ w^2 → 4*(H : ℤ)*L < w^2 := by
  constructor
  · by_contra! low
    have := res _ lp (by omega)
    omega
  intro w nw div
  obtain ⟨z,hz⟩ := div
  have zp : 0 < z := pos_of_mul_pos_right (by rw [← hz]; exact sq_pos_of_ne_zero nw)
    (Int.natCast_nonneg L)
  by_contra! low
  have b : z ≤ 4*(H : ℤ) := le_of_mul_le_mul_left (by rw [← hz,mul_comm]; exact low)
    (by exact_mod_cast lp : 0 < (L : ℤ))
  have j := res z.toNat (by omega) (by omega)
  rw [Int.toNat_of_nonneg zp.le] at j
  have sym := congrArg (fun t : ℤ => J(t | p)) hz
  change J(w^2 | p) = J((L : ℤ)*z | p) at sym
  rw [pow_two,jacobiSym.mul_left,jacobiSym.mul_left,neg,j,mul_one] at sym
  nlinarith only [sq_nonneg (J(w | p)),sym]

/-- Unscale the terminal root. The roots have product A C and the
distinguished one must be A times a divisor of C. -/
theorem terminal_factors {R a u C : ℤ} (pa : 1 ≤ a) (pc : 1 ≤ C) (pt : 0 < u)
    (prod : u*(B-u) = a*C) (dv : R*a ∣ u+a*p) :
    ∃ h l : ℤ, 0 < h ∧ 0 < l ∧ h*l = C ∧ B = a*h+l ∧ R ∣ h+p := by
  have d : a ∣ u := by
    simpa only [add_sub_cancel_right] using
      dvd_sub (dvd_trans (dvd_mul_left a R) dv) (dvd_mul_right a (p : ℤ))
  obtain ⟨h,eq⟩ := d
  have hp : 0 < h := pos_of_mul_pos_right (by rwa [← eq]) (by omega : 0 ≤ a)
  have lp : 0 < B-u := pos_of_mul_pos_right (by rw [prod]; positivity) pt.le
  refine ⟨h,B-u,hp,lp,?_,by omega,?_⟩
  · exact mul_left_cancel₀ (by omega : a ≠ 0) (by rw [← mul_assoc,← eq,prod])
  obtain ⟨w,hw⟩ := dv
  exact ⟨w,mul_left_cancel₀ (by omega : a ≠ 0) (by rw [mul_add,← eq,hw]; ring)⟩

/-- If C=g*c, g*r=4 and c divides L, then scaling the original pair
by g gives an integral recurrence. This includes C=1,2,4 unconditionally. -/
theorem Residual.terminal_full (s : Residual p v) (res : Residues p H) (lo : 4 ≤ H)
    (pa : 1 ≤ A) (hb : B.natAbs ≤ H) (pc : 0 < c) (gr : g*r = 4)
    (ch : g*c ≤ H) (div : c ∣ s.L) (line : ((g*c : ℕ) : ℤ)*v = A*p+B) :
    s.L/c ∣ g*s.x ∧ ∃ h l : ℤ, 0 < h ∧ 0 < l ∧ h*l = (g*c : ℕ) ∧ B = A*h+l ∧ (r : ℤ)*↑(s.L/c : ℕ) ∣ h+p := by
  have pg := Nat.pos_of_mul_pos_right (by omega : 0 < g*r)
  have pr := Nat.pos_of_mul_pos_left (by omega : 0 < g*r)
  obtain ⟨L,eq⟩ := div
  have pl := Nat.pos_of_mul_pos_left (show 0 < c*L by rw [← eq]; exact s.lpos)
  have neg := s.sign
  have le := Nat.le_mul_of_pos_left c pg
  rw [eq,Nat.cast_mul,jacobiSym.mul_left,res c pc (by omega),one_mul] at neg
  obtain ⟨big,gap⟩ := res.square_gap pl neg
  let d : Vieta.Params :=
    ⟨H,L,A,B,↑(g*c : ℕ),r*A,by omega,pa,by omega,by omega,
      by exact_mod_cast Nat.mul_pos pg pc,by exact_mod_cast ch,
      le_mul_of_one_le_left (by omega) (by omega),big,gap⟩
  let X := (g : ℤ)*s.x
  let Y := (g : ℤ)*s.y
  let V := A*p+B
  have pos : 0 < X := by unfold X; have := s.xpos; positivity
  have order : X ≤ Y := mul_le_mul_of_nonneg_left (by exact_mod_cast s.order) (by positivity)
  have sd : L ∣ s.x^2 := dvd_trans (by rw [eq]; exact dvd_mul_left _ _) s.square
  have dv : (L : ℤ) ∣ X^2 := by
    unfold X
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (by exact_mod_cast sd : (L : ℤ) ∣ (s.x : ℤ)^2) _
  have sum : X+Y = (L : ℤ)*V := by
    unfold X Y V
    rw [← mul_add,← Nat.cast_add,s.sum,eq,← line]
    push_cast
    ring
  have prod : d.F X Y = 0 := by
    have prod : (4 : ℤ)*s.x*s.y = c*L*(p*(v : ℤ)+1) := by
      exact_mod_cast (show 4*s.x*s.y = c*L*(p*v+1) by rw [← eq,s.product])
    have gr' : (g : ℤ)*r = 4 := by exact_mod_cast gr
    change (X+Y)^2-B*L*(X+Y)+A*↑(g*c : ℕ)*(L : ℤ)^2-r*A*L*X*Y = 0
    rw [sum]
    unfold V X Y
    push_cast at line ⊢
    linear_combination -(A*p*L^2 : ℤ)*line - (A*g*L : ℤ)*prod -
      (A*g*L*s.x*s.y : ℤ)*gr'
  obtain ⟨dl,u,pu,root,dv'⟩ := d.descent pos order dv sum prod
  have el : s.L/c = L := by rw [eq,Nat.mul_div_cancel_left _ pc]
  rw [el]
  refine ⟨by exact_mod_cast (show (L : ℤ) ∣ g*(s.x : ℤ) from dl),?_⟩
  have du : (r : ℤ)*L*A ∣ u+A*p := by
    change (r : ℤ)*A*L ∣ u+(A*p+B)-B at dv'
    rwa [mul_right_comm,← add_assoc,add_sub_cancel_right] at dv'
  exact terminal_factors (p := p) (R := (r : ℤ)*L) (C := ↑(g*c : ℕ)) pa
    (by exact_mod_cast Nat.mul_pos pg pc) pu root du

theorem Residual.terminal (s : Residual p v) (res : Residues p H) (lo : 4 ≤ H)
    (pa : 1 ≤ A) (hb : B.natAbs ≤ H) (pc : 0 < c) (gr : g*r = 4)
    (ch : g*c ≤ H) (div : c ∣ s.L) (line : ((g*c : ℕ) : ℤ)*v = A*p+B) :
    ∃ h l : ℤ, 0 < h ∧ 0 < l ∧ h*l = (g*c : ℕ) ∧ B = A*h+l ∧ (r : ℤ) ∣ h+p := by
  obtain ⟨_,h,l,a,b,d,e,f⟩ := s.terminal_full res lo pa hb pc gr ch div line
  exact ⟨h,l,a,b,d,e,dvd_trans (dvd_mul_right _ _) f⟩

end ErdosStraus.Coordinate
