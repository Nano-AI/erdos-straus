module

public import ErdosStraus.Flip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Normal form with positive parameters u,v,j,d. The map is bijective:
once p,a,b,s are given, c,u,v,j,d are uniquely determined. Conversely
at m=4, b,u,v and a coprime divisor a of bu+v determine a hit.
-/
public section
namespace ErdosStraus.Flip
variable {m p a b s c d u v j : ℕ}

structure Normal (m p a b s c d u v j : ℕ) : Prop where
  pm : 0 < m
  pa : 0 < a
  pb : 0 < b
  ab : a.Coprime b
  pc : 0 < c
  pd : 0 < d
  pu : 0 < u
  pv : 0 < v
  pj : 0 < j
  input : p = 1+m*a*b*d
  shift : s+1 = m*a*b*u
  sum : c+a+b = m*a*b*v
  label : a*j = b*u+v
  balance : d+u+j = m*b*u*v

private theorem product_iff (pm : 0 < m) (pa : 0 < a) (pb : 0 < b) (ep : p = 1+m*a*b*d)
    (es : s+1 = m*a*b*u) (ec : c+a+b = m*a*b*v) :
    p*a+b = s*c ↔ a*(d+u)+(b*u+v) = a*(m*b*u*v) := by
  have pos : 0 < m*a*b := by positivity
  have step : p*a+b = s*c ↔ a*d+v = u*c := by
    conv_rhs => rw [← Nat.mul_right_inj pos.ne']
    rw [mul_add (m*a*b),← ec,← mul_assoc (m*a*b) u,← es,add_mul,one_mul]
    rw [show m*a*b*(a*d)+(c+a+b) = p*a+b+c by rw [ep]; ring]
    exact (Nat.add_right_cancel_iff).symm
  have ex : a*d+v = u*c ↔ a*d+v+u*(a+b) = u*c+u*(a+b) := Nat.add_right_cancel_iff.symm
  rw [step,ex]
  rw [show a*d+v+u*(a+b) = a*(d+u)+(b*u+v) by ring]
  rw [show u*c+u*(a+b) = a*(m*b*u*v) by
    rw [← mul_add,← add_assoc,ec]; ring]

theorem Hit.normal (f : Hit m p a b s) (hp : 1 < p) :
    ∃ c d u v j, Normal m p a b s c d u v j := by
  obtain ⟨c,ec⟩ := f.div
  obtain ⟨d,pd,ep⟩ := f.modulus hp
  obtain ⟨u,es⟩ := f.two
  obtain ⟨v,ev⟩ := f.cofactor hp ec
  have pb := f.pb
  have pc := Nat.pos_of_mul_pos_left (show 0 < s*c by rw [← ec]; omega)
  have pu := Nat.pos_of_mul_pos_left (show 0 < m*a*b*u by rw [← es]; omega)
  have pv := Nat.pos_of_mul_pos_left (show 0 < m*a*b*v by rw [← ev]; omega)
  have h := (product_iff f.pm f.pa pb ep es ev).mp ec
  obtain ⟨j,ej⟩ := (show a ∣ b*u+v from (Nat.dvd_add_iff_right (dvd_mul_right a (d+u))).mpr
    (by rw [h]; exact dvd_mul_right _ _))
  have pj := Nat.pos_of_mul_pos_left (show 0 < a*j by rw [← ej]; omega)
  rw [ej,← mul_add] at h
  exact ⟨c,d,u,v,j,f.pm,f.pa,pb,f.ab,pc,pd,pu,pv,pj,ep,es,ev,ej.symm,
    Nat.eq_of_mul_eq_mul_left f.pa h⟩

theorem Normal.product (r : Normal m p a b s c d u v j) : p*a+b = s*c := by
  rw [product_iff r.pm r.pa r.pb r.input r.shift r.sum,← r.label,← mul_add,r.balance]

theorem Normal.hit (r : Normal m p a b s c d u v j) : Hit m p a b s :=
  ⟨r.pm,r.pa,r.pb,r.ab,⟨c,r.product⟩,⟨u,r.shift⟩,⟨u+d,by rw [r.input,mul_add,← r.shift]; omega⟩⟩

theorem Normal.unique {c' d' u' v' j' : ℕ}
    (r : Normal m p a b s c d u v j) (t : Normal m p a b s c' d' u' v' j') :
    c = c' ∧ d = d' ∧ u = u' ∧ v = v' ∧ j = j' := by
  have pm := r.pm
  have pa := r.pa
  have pb := r.pb
  have ps : 0 < s := Nat.pos_of_mul_pos_right (show 0 < s*c by rw [← r.product]; omega)
  have pos : 0 < m*a*b := by positivity
  have ec := Nat.eq_of_mul_eq_mul_left ps (r.product.symm.trans t.product)
  have ed := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel (r.input.symm.trans t.input))
  have eu := Nat.eq_of_mul_eq_mul_left pos (r.shift.symm.trans t.shift)
  subst c'; subst u'
  have ev := Nat.eq_of_mul_eq_mul_left pos (r.sum.symm.trans t.sum)
  subst v'
  exact ⟨rfl,ed,rfl,rfl,Nat.eq_of_mul_eq_mul_left pa (r.label.trans t.label.symm)⟩

theorem lower (pb : 0 < b) (pu : 0 < u) (pv : 0 < v) (pa : 0 < a)
    (e : a*j = b*u+v) : b*u*v+u+j ≤ 4*b*u*v := by
  have jle := Nat.le_mul_of_pos_left j pa
  rw [e] at jle
  have := Nat.le_mul_of_pos_left u pb
  have := Nat.le_mul_of_pos_right (b*u) pv
  have := Nat.le_mul_of_pos_left v (Nat.mul_pos pb pu)
  rw [show 4*b*u*v = 4*(b*u*v) by ring]
  omega

theorem construct (pa : 0 < a) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v)
    (ab : a.Coprime b) (dv : a ∣ b*u+v) :
    ∃ p s c d j, Normal 4 p a b s c d u v j := by
  obtain ⟨j,ej⟩ := dv
  have pj := Nat.pos_of_mul_pos_left (show 0 < a*j by rw [← ej]; omega)
  have lo := lower pb pu pv pa ej.symm
  let d := 4*b*u*v-(u+j)
  let c := 4*a*b*v-(a+b)
  let s := 4*a*b*u-1
  have m : 0 < 4*a*b*u := by positivity
  have md : 0 < b*u*v := by positivity
  have mc : a+b < 4*a*b*v := by
    have := Nat.le_mul_of_pos_right a pb
    have := Nat.le_mul_of_pos_left b pa
    have := Nat.le_mul_of_pos_right (a*b) pv
    rw [show 4*a*b*v = 4*(a*b*v) by ring]
    omega
  exact ⟨1+4*a*b*d,s,c,d,j,by decide,pa,pb,ab,by unfold c; omega,by unfold d; omega,pu,pv,pj,
    rfl,by unfold s; omega,by unfold c; omega,ej.symm,by unfold d; omega⟩

end ErdosStraus.Flip
