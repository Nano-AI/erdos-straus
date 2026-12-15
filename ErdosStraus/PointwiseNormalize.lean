module

public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The relative gcd coordinates of a representation of a reduced rational by
three unit fractions. The denominators may coincide. All coordinates are
natural numbers, and all identities are exact.
-/
public section
namespace ErdosStraus.Pointwise

/-- The three fixed parts of the denominators are n₁,n₂,n₃. Their complements
in n are P₁,P₂,P₃. The moving parts are a*c*d, b*c*d and a*b*d. -/
structure Row (m n : ℕ) where
  n₁ : ℕ
  n₂ : ℕ
  n₃ : ℕ
  P₁ : ℕ
  P₂ : ℕ
  P₃ : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  num : 0 < m
  den : 0 < n
  red : m.Coprime n
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  part₁ : n₁*P₁ = n
  part₂ : n₂*P₂ = n
  part₃ : n₃*P₃ = n
  unit₁ : P₁.Coprime (a*c*d)
  unit₂ : P₂.Coprime (b*c*d)
  unit₃ : P₃.Coprime (a*b*d)
  primitive : Nat.gcd (Nat.gcd P₁ P₂) P₃ = 1
  ab : a.Coprime b
  ac : a.Coprime c
  bc : b.Coprime c
  first : P₂*a ≤ P₁*b
  second : P₃*c ≤ P₂*a
  eq : m*a*b*c*d = P₁*b + P₂*a + P₃*c

variable {m n x y z : ℕ}

namespace Row

@[expose] def denoms (r : Row m n) : ℕ × ℕ × ℕ :=
  (r.n₁*(r.a*r.c*r.d), r.n₂*(r.b*r.c*r.d), r.n₃*(r.a*r.b*r.d))

theorem pos₁ (r : Row m n) : 0 < r.P₁ :=
  Nat.pos_of_mul_pos_left (r.part₁.symm ▸ r.den : 0 < r.n₁*r.P₁)

theorem pos₂ (r : Row m n) : 0 < r.P₂ :=
  Nat.pos_of_mul_pos_left (r.part₂.symm ▸ r.den : 0 < r.n₂*r.P₂)

theorem pos₃ (r : Row m n) : 0 < r.P₃ :=
  Nat.pos_of_mul_pos_left (r.part₃.symm ▸ r.den : 0 < r.n₃*r.P₃)

end Row

private theorem reducePair (hn : 0 < n) (hx : 0 < x) :
    ∃ s P X : ℕ, s*P = n ∧ s*X = x ∧ 0 < P ∧ 0 < X ∧ P.Coprime X := by
  obtain ⟨P,hP⟩ := Nat.gcd_dvd_left n x
  obtain ⟨X,hX⟩ := Nat.gcd_dvd_right n x
  refine ⟨n.gcd x,P,X,hP.symm,hX.symm,Nat.pos_of_mul_pos_left (hP ▸ hn : 0 < n.gcd x * P),
    Nat.pos_of_mul_pos_left (hX ▸ hx : 0 < n.gcd x * X),?_⟩
  show Nat.gcd P X = 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left x hn)
  rw [← Nat.gcd_mul_left,← hP,← hX,mul_one]

private theorem ordered {s S t T X Y : ℕ} (hn : 0 < n)
    (hs : s*S = n) (ht : t*T = n) (h : s*X ≤ t*Y) : T*X ≤ S*Y := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = S*T*(s*X) := by rw [← hs]; ring
    _ ≤ S*T*(t*Y) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← ht]; ring

private theorem primitive {P Q R X Y Z : ℕ}
    (hP : P ∣ n) (h : m.Coprime n) (hX : P.Coprime X)
    (hY : Q.Coprime Y) (hZ : R.Coprime Z)
    (e : m*X*Y*Z = P*Y*Z + Q*X*Z + R*X*Y) :
    Nat.gcd (Nat.gcd P Q) R = 1 := by
  let g := Nat.gcd (Nat.gcd P Q) R
  have l : g ∣ P := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have k : g ∣ Q := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have f : g ∣ R := Nat.gcd_dvd_right _ _
  have u : g.Coprime (m*X*Y*Z) :=
    (((h.symm.of_dvd_left (dvd_trans l hP)).mul_right (hX.of_dvd_left l)).mul_right
      (hY.of_dvd_left k)).mul_right (hZ.of_dvd_left f)
  apply u.eq_one_of_dvd
  rw [e]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left l _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left k _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left f _) _)

private theorem splitFactor {P X Y Z : ℕ}
    (h : P.Coprime X) (dv : X ∣ P*(Y*Z)) (g : Nat.gcd (Nat.gcd X Y) Z = 1) :
    X = X.gcd Y * X.gcd Z ∧ (X.gcd Y).Coprime (X.gcd Z) := by
  have co : (X.gcd Y).Coprime (X.gcd Z) :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right X Z) (show (X.gcd Y).Coprime Z from g)
  refine ⟨Nat.dvd_antisymm ?_ (co.mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)),co⟩
  have t := Nat.gcd_mul_right_dvd_mul_gcd X Y Z
  rwa [Nat.gcd_eq_left_iff_dvd.mpr (h.symm.dvd_of_dvd_mul_left dv)] at t

private theorem threeFactors {P Q R X Y Z : ℕ}
    (hX : P.Coprime X) (hY : Q.Coprime Y) (hZ : R.Coprime Z)
    (g : Nat.gcd (Nat.gcd X Y) Z = 1)
    (e : m*X*Y*Z = P*Y*Z + Q*X*Z + R*X*Y) :
    ∃ a b c : ℕ, X = a*c ∧ Y = b*c ∧ Z = a*b ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  have dx : X ∣ P*(Y*Z) := by
    rw [← mul_assoc]
    apply (Nat.dvd_add_iff_left (show X ∣ Q*X*Z from ⟨Q*Z,by ring⟩)).mpr
    apply (Nat.dvd_add_iff_left (show X ∣ R*X*Y from ⟨R*Y,by ring⟩)).mpr
    rw [← e]
    exact ⟨m*Y*Z,by ring⟩
  have dy : Y ∣ Q*(X*Z) := by
    rw [← mul_assoc]
    apply (Nat.dvd_add_iff_right (show Y ∣ P*Y*Z from ⟨P*Z,by ring⟩)).mpr
    apply (Nat.dvd_add_iff_left (show Y ∣ R*X*Y from ⟨R*X,by ring⟩)).mpr
    rw [← e]
    exact ⟨m*X*Z,by ring⟩
  have dz : Z ∣ R*(X*Y) := by
    rw [← mul_assoc]
    apply (Nat.dvd_add_iff_right (show Z ∣ P*Y*Z + Q*X*Z from ⟨P*Y + Q*X,by ring⟩)).mpr
    rw [← e]
    exact dvd_mul_left _ _
  obtain ⟨ex,cx⟩ := splitFactor hX dx g
  obtain ⟨ey,cy⟩ := splitFactor hY dy (by rw [Nat.gcd_comm Y X]; exact g)
  obtain ⟨ez,cz⟩ := splitFactor hZ dz (by rw [Nat.gcd_assoc,Nat.gcd_comm Z]; exact g)
  rw [Nat.gcd_comm Y X] at ey cy
  rw [Nat.gcd_comm Z X,Nat.gcd_comm Z Y] at ez cz
  exact ⟨_,_,_,ex.trans (mul_comm _ _),ey.trans (mul_comm _ _),ez,cz,cx.symm,cy.symm⟩

/-- Every sorted solution has a row. In particular the relative gcd
description loses no solutions at primes dividing several denominators. -/
theorem exists_row (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (eq : m*x*y*z = n*(y*z+x*z+x*y)) :
    ∃ r : Row m n, r.denoms = (x,y,z) := by
  have hy := lt_of_lt_of_le hx hxy
  have hz := lt_of_lt_of_le hy hyz
  obtain ⟨s,P,X,hP,rX,pP,pX,uX⟩ := reducePair hn hx
  obtain ⟨t,Q,Y,hQ,rY,pQ,pY,uY⟩ := reducePair hn hy
  obtain ⟨u,R,Z,hR,rZ,pR,pZ,uZ⟩ := reducePair hn hz
  rw [← rX,← rY,← rZ] at eq
  rw [← rX,← rY] at hxy
  rw [← rY,← rZ] at hyz
  have xy := ordered hn hP hQ hxy
  have yz := ordered hn hQ hR hyz
  have ps := Nat.pos_of_mul_pos_right (show 0 < s*P from hP.symm ▸ hn)
  have pt := Nat.pos_of_mul_pos_right (show 0 < t*Q from hQ.symm ▸ hn)
  have pu := Nat.pos_of_mul_pos_right (show 0 < u*R from hR.symm ▸ hn)
  have e : m*X*Y*Z = P*Y*Z + Q*X*Z + R*X*Y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < s*t*u by positivity)
    calc
      _ = m*(s*X)*(t*Y)*(u*Z) := by ring
      _ = _ := eq
      _ = s*P*((t*Y)*(u*Z)) + t*Q*((s*X)*(u*Z)) + u*R*((s*X)*(t*Y)) := by
        rw [hP,hQ,hR]; ring
      _ = _ := by ring
  have prim := primitive (show P ∣ n from ⟨s,by rw [← hP,mul_comm]⟩) co uX uY uZ e
  let d := Nat.gcd (Nat.gcd X Y) Z
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ pX)
  obtain ⟨U,hU⟩ := (show d ∣ X from dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  obtain ⟨V,hV⟩ := (show d ∣ Y from dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  obtain ⟨W,hW⟩ := (show d ∣ Z from Nat.gcd_dvd_right _ _)
  have one : Nat.gcd (Nat.gcd U V) W = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left,← hU,← hV,← hW,mul_one]
  have f : m*d*U*V*W = P*V*W + Q*U*W + R*U*V := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd)
    calc
      _ = m*X*Y*Z := by rw [hU,hV,hW]; ring
      _ = _ := e
      _ = _ := by rw [hU,hV,hW]; ring
  obtain ⟨a,b,c,ea,eb,ec,ab,ac,bc⟩ := threeFactors
    (uX.of_dvd_right (show U ∣ X by rw [hU]; exact dvd_mul_left _ _))
    (uY.of_dvd_right (show V ∣ Y by rw [hV]; exact dvd_mul_left _ _))
    (uZ.of_dvd_right (show W ∣ Z by rw [hW]; exact dvd_mul_left _ _)) one f
  have ex : X = a*c*d := by rw [hU,ea,mul_comm d]
  have ey : Y = b*c*d := by rw [hV,eb,mul_comm d]
  have ez : Z = a*b*d := by rw [hW,ec,mul_comm d]
  rw [ex] at pX uX xy rX
  rw [ey] at pY uY xy yz rY
  rw [ez] at uZ yz rZ
  have pa := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pX)
  have pb := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pY)
  have pc := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pX)
  have line : m*a*b*c*d = P*b + Q*a + R*c := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a*b*c by positivity)
    rw [ea,eb,ec] at f
    calc
      _ = m*d*(a*c)*(b*c)*(a*b) := by ring
      _ = _ := f
      _ = _ := by ring
  have left : Q*a ≤ P*b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pc hd)
    simpa only [mul_assoc] using xy
  have right : R*c ≤ Q*a := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pb hd)
    calc
      _ = R*(b*c*d) := by ring
      _ ≤ Q*(a*b*d) := yz
      _ = _ := by ring
  refine ⟨⟨s,t,u,P,Q,R,a,b,c,d,hm,hn,co,pa,pb,pc,hd,hP,hQ,hR,
    uX,uY,uZ,prim,ab,ac,bc,left,right,line⟩,?_⟩
  exact Prod.ext rX (Prod.ext rY rZ)

end ErdosStraus.Pointwise
