module

public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Seven nonempty subsets of three denominators.

A, L and G label xz, xy and yz. S, B and C label x, y and z.
D is the common part. Only coprimality between incomparable labels is
required to recover these seven factors from the gcds.
-/
public section
namespace ErdosStraus.Allocation

structure Factors where
  D : ℕ
  A : ℕ
  L : ℕ
  S : ℕ
  B : ℕ
  C : ℕ
  G : ℕ
  dp : 0 < D
  ap : 0 < A
  lp : 0 < L
  sp : 0 < S
  bp : 0 < B
  cp : 0 < C
  gp : 0 < G
  xy : (A*S).Coprime (B*G)
  xz : (L*S).Coprime (C*G)
  yz : (B*L).Coprime (A*C)

namespace Factors
variable (u : Factors)

@[expose] def n := u.D*u.A*u.L*u.S*u.B*u.C*u.G
@[expose] def left := u.D*u.A*u.L*u.S
@[expose] def right := u.D*u.B*u.L*u.G
@[expose] def middle := u.D*u.A*u.C*u.G

theorem npos : 0 < u.n := by
  have := u.dp; have := u.ap; have := u.lp; have := u.sp
  have := u.bp; have := u.cp; have := u.gp
  unfold n; positivity

theorem lpos : 0 < u.left :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos u.dp u.ap) u.lp) u.sp

theorem rpos : 0 < u.right :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos u.dp u.bp) u.lp) u.gp

theorem mpos : 0 < u.middle :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos u.dp u.ap) u.cp) u.gp

theorem gcd_left {X : ℕ} (co : (u.B*u.C*u.G).Coprime X) :
    Nat.gcd u.n (u.left*X) = u.left := by
  rw [show u.n = u.left*(u.B*u.C*u.G) by unfold n left; ring,
    Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one.mp co,mul_one]

theorem gcd_right {K : ℕ} (co : (u.A*u.S*u.C).Coprime K) :
    Nat.gcd u.n (u.right*K) = u.right := by
  rw [show u.n = u.right*(u.A*u.S*u.C) by unfold n right; ring,
    Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one.mp co,mul_one]

theorem gcd_middle {Z : ℕ} (co : (u.L*u.S*u.B).Coprime Z) :
    Nat.gcd u.n (u.middle*Z) = u.middle := by
  rw [show u.n = u.middle*(u.L*u.S*u.B) by unfold n middle; ring,
    Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one.mp co,mul_one]

theorem gcd_xy : Nat.gcd u.left u.right = u.D*u.L := by
  rw [show u.left = u.D*u.L*(u.A*u.S) by unfold left; ring,
    show u.right = u.D*u.L*(u.B*u.G) by unfold right; ring,
    Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one.mp u.xy,mul_one]

theorem gcd_xz : Nat.gcd u.left u.middle = u.D*u.A := by
  rw [show u.left = u.D*u.A*(u.L*u.S) by unfold left; ring,
    show u.middle = u.D*u.A*(u.C*u.G) by unfold middle; ring,
    Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one.mp u.xz,mul_one]

theorem gcd_yz : Nat.gcd u.right u.middle = u.D*u.G := by
  rw [show u.right = u.D*u.G*(u.B*u.L) by unfold right; ring,
    show u.middle = u.D*u.G*(u.A*u.C) by unfold middle; ring,
    Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one.mp u.yz,mul_one]

theorem gcd_xyz : Nat.gcd (Nat.gcd u.left u.right) (Nat.gcd u.left u.middle) = u.D := by
  have co := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp u.yz).2).1
  rw [u.gcd_xy,u.gcd_xz,Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one.mp co,mul_one]

/-- Recovery uses gcds only, with no squarefreeness hypothesis on n. -/
theorem recover {v : Factors} (l : u.left = v.left) (r : u.right = v.right)
    (m : u.middle = v.middle) : u = v := by
  have dd : u.D = v.D := by rw [←u.gcd_xyz,l,r,m,v.gcd_xyz]
  have dl : u.L = v.L := by
    apply Nat.eq_of_mul_eq_mul_left u.dp
    rw [←u.gcd_xy,l,r,v.gcd_xy,dd]
  have da : u.A = v.A := by
    apply Nat.eq_of_mul_eq_mul_left u.dp
    rw [←u.gcd_xz,l,m,v.gcd_xz,dd]
  have dg : u.G = v.G := by
    apply Nat.eq_of_mul_eq_mul_left u.dp
    rw [←u.gcd_yz,r,m,v.gcd_yz,dd]
  have ds : u.S = v.S := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos v.dp v.ap) v.lp)
    unfold left at l
    rwa [dd,da,dl] at l
  have db : u.B = v.B := by
    apply Nat.eq_of_mul_eq_mul_left v.dp
    apply Nat.eq_of_mul_eq_mul_right v.lp
    apply Nat.eq_of_mul_eq_mul_right v.gp
    unfold right at r
    rwa [dd,dl,dg] at r
  have dc : u.C = v.C := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos v.dp v.ap)
    apply Nat.eq_of_mul_eq_mul_right v.gp
    unfold middle at m
    rwa [dd,da,dg] at m
  cases u
  cases v
  simp_all only

end Factors
end ErdosStraus.Allocation
