module

public import ErdosStraus
public import Mathlib.Data.Nat.GCD.Basic

/-!
Remove the prime from each affected denominator. The resulting equation
has two weights A and B. One normalization works for both placements
(A,B)=(p,1) and (1,p). It retains the actual denominators.
-/
public section
namespace ErdosStraus.Placement

structure Shape (a b c : ℕ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  bc : b.Coprime c
  div : a ∣ b+c

@[expose] def Hit (m A B a b c : ℕ) : Prop := m*a*b*c ∣ A*a+B*(b+c)

variable {m A B x y z a b c g d h : ℕ}

theorem coprime_sum (co : b.Coprime c) : (b*c).Coprime (b+c) :=
  (Nat.coprime_self_add_right.mpr co).mul_left (Nat.coprime_add_self_right.mpr co.symm)

theorem Shape.pairwise (s : Shape a b c) : a.Coprime b ∧ a.Coprime c :=
  Nat.coprime_mul_iff_right.mp
    (Nat.Coprime.coprime_dvd_left s.div (coprime_sum s.bc).symm)

theorem Shape.bound (s : Shape a b c) : b+c ≤ b*c+1 := by
  have e : 1*c+ b*1 ≤ b*c+1 := by
    have b1 : 1 ≤ b := s.pb
    have c1 : 1 ≤ c := s.pc
    obtain ⟨u,bu⟩ := Nat.exists_eq_add_of_le b1
    obtain ⟨v,cv⟩ := Nat.exists_eq_add_of_le c1
    rw [bu,cv,one_mul,mul_one,add_mul,one_mul,mul_add,mul_one]
    omega
  rw [one_mul,mul_one] at e
  omega

theorem Shape.small (s : Shape a b c) (eq : b+c = a*h) : 0 < h ∧ h ≤ b*c+1 := by
  have pos := Nat.pos_of_mul_pos_left (show 0 < a*h by rw [← eq]; exact Nat.add_pos_left s.pb _)
  exact ⟨pos,(Nat.le_mul_of_pos_left h s.pa).trans (eq ▸ s.bound)⟩

theorem hit_iff (pa : 0 < a) (eq : b+c = a*h) :
    Hit m A B a b c ↔ m*(b*c) ∣ A+B*h := by
  unfold Hit
  rw [eq,show m*a*b*c = a*(m*(b*c)) by ring,show A*a+B*(a*h) = a*(A+B*h) by ring]
  exact Nat.mul_dvd_mul_iff_left pa

/-- Extract the normalized parameters after taking d = gcd(y,z).
Here the two shorter factors of y,z are denoted by c,b respectively. -/
private theorem parameters (hx : 0 < x) (hd : 0 < d) (hb : 0 < b) (hc : 0 < c)
    (co : b.Coprime c) (cx : x.Coprime A) (cd : d.Coprime B) (ct : (b*c).Coprime B)
    (eq : m*x*d*(b*c) = A*d*(b*c)+B*x*(b+c)) :
    ∃ g a, 0 < g ∧ Shape a b c ∧ x = g*(b*c) ∧ d = g*a ∧ m*g*a*b*c = A*a+B*(b+c) := by
  have db : b*c ∣ B*x*(b+c) := (Nat.dvd_add_iff_right (dvd_mul_left _ (A*d))).mpr
    (by rw [← eq]; exact dvd_mul_left _ _)
  have bc := ct.dvd_mul_left.mp ((coprime_sum co).dvd_mul_right.mp db)
  obtain ⟨g,eg⟩ := bc
  rw [mul_comm (b*c)] at eg
  have pg := Nat.pos_of_mul_pos_right (show 0 < g*(b*c) by rwa [← eg])
  have e : m*g*d*(b*c) = A*d+B*g*(b+c) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hb hc)
    calc
      _ = m*x*d*(b*c) := by rw [eg]; ring
      _ = _ := by rw [eq,eg]; ring
  have gA := Nat.Coprime.coprime_dvd_left (show g ∣ x by rw [eg]; exact dvd_mul_right _ _) cx
  have gd : g ∣ d := by
    apply gA.dvd_mul_left.mp
    apply (Nat.dvd_add_iff_left (show g ∣ B*g*(b+c) from
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mpr
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨a,ea⟩ := gd
  have pa := Nat.pos_of_mul_pos_left (show 0 < g*a by rwa [← ea])
  have h : m*g*a*b*c = A*a+B*(b+c) := by
    apply Nat.eq_of_mul_eq_mul_left pg
    calc
      _ = m*g*d*(b*c) := by rw [ea]; ring
      _ = _ := by rw [e,ea]; ring
  have aB := Nat.Coprime.coprime_dvd_left (show a ∣ d by rw [ea]; exact dvd_mul_left _ _) cd
  have dv : a ∣ b+c := by
    apply aB.dvd_mul_left.mp
    apply (Nat.dvd_add_iff_right (dvd_mul_left a A)).mpr
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact ⟨g,a,pg,⟨pa,hb,hc,co,dv⟩,eg,ea,h⟩

/-- The factor g can be arbitrary. In particular we impose no artificial
primitivity or squarefreeness condition on the common denominator factor. -/
theorem extract (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cx : x.Coprime A) (cy : y.Coprime B) (cz : z.Coprime B)
    (eq : m*x*y*z = A*y*z+B*x*(y+z)) :
    ∃ g a b c, 0 < g ∧ Shape a b c ∧ x = g*b*c ∧ y = g*a*c ∧ z = g*a*b ∧
        m*g*a*b*c = A*a+B*(b+c) := by
  obtain ⟨c,b,co,ey,ez⟩ := Nat.exists_coprime y z
  let d := y.gcd z
  change y = c*d at ey
  change z = b*d at ez
  have hd : 0 < d := Nat.gcd_pos_of_pos_left z hy
  have hb := Nat.pos_of_mul_pos_right (show 0 < b*d by rwa [← ez])
  have hc := Nat.pos_of_mul_pos_right (show 0 < c*d by rwa [← ey])
  have cd := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left y z) cy
  rw [ey,Nat.coprime_mul_iff_left] at cy
  rw [ez,Nat.coprime_mul_iff_left] at cz
  have e : m*x*d*(b*c) = A*d*(b*c)+B*x*(b+c) := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = m*x*y*z := by rw [ey,ez]; ring
      _ = _ := by rw [eq,ey,ez]; ring
  obtain ⟨g,a,pg,sh,ex,ed,hit⟩ := parameters hx hd hb hc co.symm cx cd (cz.1.mul_left cy.1) e
  exact ⟨g,a,b,c,pg,sh,by rw [ex,mul_assoc],by rw [ey,ed,mul_comm c],
    by rw [ez,ed,mul_comm b],hit⟩

theorem assemble (eq : m*g*a*b*c = A*a+B*(b+c)) :
    m*(g*b*c)*(g*a*c)*(g*a*b) =
      A*(g*a*c)*(g*a*b)+B*(g*b*c)*(g*a*c+g*a*b) := by
  calc
    _ = m*g*a*b*c*(g^2*a*b*c) := by ring
    _ = _ := by rw [eq]; ring

end ErdosStraus.Placement
