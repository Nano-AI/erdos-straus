module

public import ErdosStraus.MultipleClass
public import ErdosStraus.ProductSearch
public import ErdosStraus.WindowUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Canonical parameters for solutions with exactly one multiple of a prime.

Write x ≤ y for the two ordinary denominators and p*k for the multiple.
Neither strict order nor any congruence class of p is assumed. The numerator
m is arbitrary. The inequality m*x ≤ 3*p below uses m ≥ 4.
-/
public section
namespace ErdosStraus.Mean

structure One (m p x y k : ℕ) : Prop where
  pos : 0 < x
  order : x ≤ y
  multiple : 0 < k
  nx : ¬p ∣ x
  ny : ¬p ∣ y
  eq : m*x*y*(p*k) = p*(y*(p*k)+x*(p*k)+x*y)

variable {m p : ℕ}

namespace One
variable {x y k : ℕ}
variable (t : One m p x y k)
include t

theorem reduced (hp : p.Prime) :
    m*x*y*k = x*y + p*k*(x+y) := by
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  calc
    _ = m*x*y*(p*k) := by ring
    _ = _ := t.eq
    _ = _ := by ring

theorem lower (hp : p.Prime) : p < m*x := by
  have hx := t.pos
  have hy := lt_of_lt_of_le hx t.order
  apply Nat.lt_of_mul_lt_mul_right (a := y*k)
  calc
    _ = p*k*y := by ring
    _ < x*y + p*k*(x+y) := by
      rw [mul_add]
      exact lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_add_of_pos_left (Nat.mul_pos hx hy))
    _ = _ := by rw [← t.reduced hp]; ring

theorem upper (hp : p.Prime) (hm : 4 ≤ m) : m*x ≤ 3*p := by
  have hx := t.pos
  have hy := lt_of_lt_of_le hx t.order
  have hk := t.multiple
  have mid : x*y ≤ x*y*k := Nat.le_mul_of_pos_right _ hk
  have xy : p*k*x ≤ p*k*y := Nat.mul_le_mul_left _ t.order
  have xp : x < p := by
    by_contra! px
    have u : p*k*y ≤ x*y*k := by
      rw [mul_right_comm p]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ px)
    have gt : 3*(x*y*k) < m*(x*y*k) :=
      Nat.mul_lt_mul_of_pos_right hm (by positivity)
    rw [show m*(x*y*k) = m*x*y*k by ring,t.reduced hp,mul_add] at gt
    omega
  have small : x*y ≤ p*k*y :=
    Nat.mul_le_mul_right _ (le_trans xp.le (Nat.le_mul_of_pos_right p hk))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hk)
  rw [← mul_assoc, t.reduced hp,mul_add,show 3*p*(y*k) = 3*(p*k*y) by ring]
  omega

/-- The product h is recovered either from x*k/y or from e*x-k.
The first formula recovers it without knowing the numerator. -/
theorem extract (hp : p.Prime) :
    ∃ e f h : ℕ, 0 < e ∧ 0 < f ∧ 0 < h ∧ m*x = p+f ∧ m*k = p*e+1 ∧
      e*x = k+h ∧ h*y = x*k ∧ e*f = m*h+1 ∧ h ∣ x^2 := by
  have hx := t.pos
  have hy := lt_of_lt_of_le hx t.order
  have hk := t.multiple
  obtain ⟨e,he⟩ := Window.lift_residue hp.one_lt
    (single_multiple_class hp t.nx t.ny t.eq)
  rw [mul_comm e,add_comm] at he
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_lt (t.lower hp)
  have first : m*x = p+(f+1) := by omega
  have identity : e*x*y = k*y+x*k := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    apply Nat.add_left_cancel (n := x*y)
    calc
      _ = (p*e+1)*x*y := by ring
      _ = m*x*y*k := by rw [← he]; ring
      _ = _ := by rw [t.reduced hp]; ring
  have ke : k < e*x := Nat.lt_of_mul_lt_mul_right (a := y)
    (by rw [identity]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hx hk))
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le ke.le
  have ph : 0 < h := by omega
  have pe := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le k) ke)
  have prod : h*y = x*k := by rw [hh,add_mul] at identity; omega
  have pair : e*(f+1) = m*h+1 := by
    apply Nat.add_left_cancel (n := p*e)
    calc
      _ = e*(p+(f+1)) := by ring
      _ = m*(e*x) := by rw [←first]; ring
      _ = _ := by rw [hh,mul_add,he]; ring
  have dv : h ∣ x^2 := by
    have a : (f+1)*k = x+p*h := by
      apply Nat.add_left_cancel (n := (f+1)*h)
      calc
        _ = (f+1)*(e*x) := by rw [hh]; ring
        _ = e*(f+1)*x := by ring
        _ = _ := by rw [pair,add_mul,mul_right_comm m h,first]; ring
    have b : h*y*(f+1) = x^2 + h*(p*x) := by
      rw [prod,show x*k*(f+1) = x*((f+1)*k) by ring,a]; ring
    apply (Nat.dvd_add_iff_left (dvd_mul_right h (p*x))).mpr
    rw [←b,mul_assoc]; exact dvd_mul_right _ _
  exact ⟨e, f+1, h, pe, by omega, ph, first, he, hh, prod, pair, dv⟩

end One

/-- The squarefree normalization chooses exactly one row per solution. -/
structure Row (m p : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  pos : 0 < a
  order : a ≤ b
  cpos : 0 < c
  dpos : 0 < d
  sf : Squarefree d
  cop : ¬p ∣ a*c*d
  first : m*(a*c*d) = p+f
  pair : e*f = m*(a^2*d)+1
  sum : c*e = a+b

namespace Row
variable (r : Row m p)

@[expose] def x := r.a*r.c*r.d
@[expose] def y := r.b*r.c*r.d
@[expose] def k := r.a*r.b*r.d

theorem epos : 0 < r.e :=
  Nat.pos_of_mul_pos_right (show 0 < r.e*r.f by rw [r.pair]; omega)

theorem fpos : 0 < r.f :=
  Nat.pos_of_mul_pos_left (show 0 < r.e*r.f by rw [r.pair]; omega)

theorem prod : r.a^2*r.d*r.y = r.x*r.k := by
  unfold x y k; ring

theorem split : r.e*r.x = r.k+r.a^2*r.d := by
  unfold x k
  calc
    _ = r.a*r.d*(r.c*r.e) := by ring
    _ = _ := by rw [r.sum]; ring

theorem last : m*r.k = p*r.e+1 := by
  apply Nat.add_right_cancel (m := m*(r.a^2*r.d))
  calc
    _ = m*(r.e*r.x) := by rw [r.split]; ring
    _ = r.e*(m*(r.a*r.c*r.d)) := by unfold x; ring
    _ = _ := by rw [r.first,mul_add,r.pair]; ring

theorem one (hp : p.Prime) : One m p r.x r.y r.k := by
  have ha := r.pos
  have hb := lt_of_lt_of_le ha r.order
  have hc := r.cpos
  have hd := r.dpos
  have nk : ¬p ∣ r.k := by
    intro dvd
    have h := Nat.dvd_mul_left_of_dvd dvd m
    rw [r.last] at h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p r.e)).mpr h)
  refine ⟨by unfold x; positivity,
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ r.order),
    by unfold k; positivity,r.cop,?_,?_⟩
  · intro dv
    have h := Nat.dvd_mul_left_of_dvd dv (r.a^2*r.d)
    rw [r.prod] at h
    exact (hp.dvd_mul.mp h).elim r.cop nk
  · calc
      _ = p*((m*r.k)*r.x*r.y) := by ring
      _ = p*(r.x*r.y + p*((r.e*r.x)*r.y)) := by rw [r.last]; ring
      _ = _ := by rw [r.split,add_mul,r.prod]; ring

end Row
variable {x y k : ℕ}

theorem One.parameters (t : One m p x y k) (hp : p.Prime) :
    ∃ r : Row m p, r.x = x ∧ r.y = y ∧ r.k = k := by
  obtain ⟨e,f,h,_,_,ph,first,_,split,prod,pair,dv⟩ := t.extract hp
  obtain ⟨a,da,ha⟩ := squareStep_split ph
  have ps := (squareStep_spec ph).1
  have pa := Nat.pos_of_dvd_of_pos da ps
  obtain ⟨d,dd⟩ := da
  have pd := Nat.pos_of_mul_pos_left (show 0 < a*d by rwa [←dd])
  have dh : h = d*a^2 := by rw [ha,dd]; ring
  have sf := (squareStep_eq_iff_squarefree ph dh).mp (by rw [dd,mul_comm])
  obtain ⟨c,cc⟩ := (squareStep_iff ph x).mp dv
  have pc := Nat.pos_of_mul_pos_left (show 0 < squareStep h ph*c by rw [←cc]; exact t.pos)
  have xc : x = a*c*d := by rw [cc,dd]; ring
  have sum : a*(c*e)*d = k+a*a*d := by
    rw [show a*(c*e)*d = e*x by rw [xc]; ring,split,dh]; ring
  have ac : a ≤ c*e := by
    apply Nat.le_of_mul_le_mul_left _ pa
    apply Nat.le_of_mul_le_mul_right _ pd
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ac
  have kc : k = a*b*d := by
    rw [hb,mul_add,add_mul,mul_right_comm a b d] at sum
    rw [mul_right_comm a b d]
    omega
  have yc : y = b*c*d := by
    apply Nat.eq_of_mul_eq_mul_left ph
    rw [prod,xc,kc,dh]; ring
  have ab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ pc
    apply Nat.le_of_mul_le_mul_right _ pd
    simpa only [xc,yc] using t.order
  exact ⟨⟨a,b,c,d,e,f,pa,ab,pc,pd,sf,by rw [←xc]; exact t.nx,
    by rw [←xc,first],by rw [pair,dh,mul_comm d],hb⟩,xc.symm,yc.symm,kc.symm⟩


/-- Even the two ordinary denominators suffice to recover the row. -/
theorem Row.unique (hp : p.Prime) {r s : Row m p} (ex : r.x = s.x)
    (ey : r.y = s.y) : r = s := by
  have hx := (s.one hp).pos
  have hy := lt_of_lt_of_le hx (s.one hp).order
  have ek : r.k = s.k := by
    have e : (m*s.x*s.y)*r.k = s.x*s.y + p*r.k*(s.x+s.y) := by
      simpa only [ex,ey] using (r.one hp).reduced hp
    have u := (s.one hp).reduced hp
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hy)
    apply Nat.add_left_cancel (n := p*r.k*s.k*(s.x+s.y))
    calc
      _ = (m*s.x*s.y*s.k)*r.k := by rw [u]; ring
      _ = (m*s.x*s.y*r.k)*s.k := by ring
      _ = _ := by rw [e]; ring
  have ef : r.f = s.f := by
    apply Nat.add_left_cancel (n := p)
    rw [←r.first,←s.first]
    exact congrArg (m*·) ex
  have ee : r.e = s.e := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    have h := r.last
    rw [ek,s.last] at h
    omega
  have heq : r.a^2*r.d = s.a^2*s.d := by
    apply Nat.eq_of_mul_eq_mul_right hy
    rw [←ey,r.prod,ey,s.prod,ex,ek]
  obtain ⟨ea,ed⟩ := Window.same_factors r.pos r.dpos s.pos r.sf s.sf heq
  have ec : r.c = s.c := by
    apply Nat.eq_of_mul_eq_mul_left s.pos
    apply Nat.eq_of_mul_eq_mul_right s.dpos
    unfold Row.x at ex
    rwa [ea,ed] at ex
  have eb : r.b = s.b := by
    apply Nat.add_left_cancel (n := s.a)
    rw [←ea,←r.sum,ea,←s.sum,ec,ee]
  cases r
  cases s
  simp_all only

/-- The input to the mean bound consists of the two ordinary denominators,
in weak order, and the quotient of the third by p. -/
abbrev Solution (m p : ℕ) := {q : ℕ × ℕ × ℕ // One m p q.1 q.2.1 q.2.2}

def Row.solution (hp : p.Prime) (r : Row m p) : Solution m p :=
  ⟨(r.x,r.y,r.k),r.one hp⟩

noncomputable def parametersEquiv (m : ℕ) (hp : p.Prime) :
    Row m p ≃ Solution m p :=
  Equiv.ofBijective (Row.solution hp) <| by
    constructor
    · intro r s eq
      exact Row.unique hp (congrArg (fun t => t.val.1) eq)
        (congrArg (fun t => t.val.2.1) eq)
    · rintro ⟨⟨x,y,k⟩,t⟩
      obtain ⟨r,hx,hy,hk⟩ := One.parameters t hp
      exact ⟨r,Subtype.ext (Prod.ext hx (Prod.ext hy hk))⟩

/-- The five entries used in the analytic upper bound determine the row.
The factor b is redundant. -/
def Row.key (r : Row m p) : ℕ × ℕ × ℕ × ℕ × ℕ := (r.a,r.c,r.d,r.e,r.f)

theorem Row.key_injective : Function.Injective (Row.key (m := m) (p := p)) := by
  intro r s h
  obtain ⟨ea,ec,ed,ee,ef⟩ : r.a = s.a ∧ r.c = s.c ∧ r.d = s.d ∧
      r.e = s.e ∧ r.f = s.f := by simpa only [key,Prod.mk.injEq] using h
  have eb : r.b = s.b := by
    apply Nat.add_left_cancel (n := s.a)
    rw [←ea,←r.sum,ea,←s.sum,ec,ee]
  cases r
  cases s
  simp_all only

theorem Row.range_four (hp : p.Prime) (r : Row 4 p) :
    p < 4*(r.a*r.c*r.d) ∧ 4*(r.a*r.c*r.d) ≤ 3*p :=
  ⟨(r.one hp).lower hp,(r.one hp).upper hp le_rfl⟩

end ErdosStraus.Mean
