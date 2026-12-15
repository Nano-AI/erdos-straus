module

public import ErdosStraus.GcdFactor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Use only auxiliary divisors q larger than the fixed parameters and
smaller than √p. The three stripped entries then have a strict order.
For fixed g,a and fixed weights, each column determines q. Thus a
forbidden stripped value can cost at most three choices of q.
-/
public section
namespace ErdosStraus.GcdProfile
open Flip
variable {p A B g a b c q q' b' c' : ℕ}

theorem value_lower (hp : 0 < p) (pg : 0 < g) (pa : 0 < a) (w : Weights p A B) :
    p ≤ value A B g a := by
  have hl : 0 < 4*g*a := by positivity
  unfold value
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact le_trans ((Nat.le_mul_of_pos_right _ pa).trans (Nat.le_mul_of_pos_left _ hl))
      (Nat.le_add_left _ _)
  · rw [pow_two]
    exact le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_add_right _ _)

theorem Data.triangular (r : Data p A B g a b c) (eq : q+B = 4*g*a*b)
    (lo : 4*g*a*a < q) (hi : q^2 < p) : a < b ∧ b < c := by
  have strict := hi.trans_le (value_lower (by omega) r.pg r.sh.pa r.w)
  have le : q+B < 4*g*a*c := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [r.factor eq,mul_add,pow_two] at *
    omega
  exact ⟨Nat.lt_of_mul_lt_mul_left (show 4*g*a*a < 4*g*a*b by omega),
    Nat.lt_of_mul_lt_mul_left (show 4*g*a*b < 4*g*a*c by omega)⟩

theorem Data.distinct (r : Data p A B g a b c) (ab : a < b) (bc : b < c) :
    Function.Injective (core g a b c).entry := by
  have ha := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ab r.pg) r.sh.pc
  have hb := Nat.mul_lt_mul_of_pos_left bc (Nat.mul_pos r.pg r.sh.pa)
  intro i j e
  cases i <;> cases j <;> simp only [core,Tower.Row.entry] at e <;> first | rfl | omega

private theorem same_left (prod : b*c = b'*c') (sum : b+c = b'+c') (larger : b' < c') :
    b' ≤ b := by
  by_contra! lt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt.le
  have ex : c = c'+k := by omega
  rw [ex,hk,mul_add,add_mul] at prod
  have e : b*k = c'*k := by rw [mul_comm c']; omega
  have eq := Nat.eq_of_mul_eq_mul_right (show 0 < k by omega) e
  omega

theorem column (hp : 0 < p)
    (r : Data p A B g a b c) (e : q+B = 4*g*a*b) (h : b < c)
    (r' : Data p A B g a b' c') (e' : q'+B = 4*g*a*b') (h' : b' < c')
    (i : Tower.Column) (same : (core g a b c).entry i = (core g a b' c').entry i) : q = q' := by
  cases i <;> simp only [core,Tower.Row.entry] at same
  · rw [mul_assoc,mul_assoc] at same
    have prod := Nat.eq_of_mul_eq_mul_left r.pg same
    have f := r.eq
    have f' := r'.eq
    rw [mul_assoc (4*g*a),prod,← mul_assoc] at f
    have sum := Nat.eq_of_mul_eq_mul_left (weight_pos hp r.w).2
      (Nat.add_left_cancel (f.symm.trans f'))
    have eb := le_antisymm (same_left prod.symm sum.symm h) (same_left prod sum h')
    rw [eb] at e
    omega
  · have ec := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos r.pg r.sh.pa) same
    subst c'
    have eq : q*(4*g*a*c-B) = value A B g a := by
      rw [Nat.mul_sub,r.factor e,Nat.add_sub_cancel]
    have eq' : q'*(4*g*a*c-B) = value A B g a := by
      rw [Nat.mul_sub,r'.factor e',Nat.add_sub_cancel]
    have pos := hp.trans_le (value_lower hp r.pg r.sh.pa r.w)
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (eq.symm ▸ pos))
      (eq.trans eq'.symm)
  · have eb := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos r.pg r.sh.pa) same
    rw [eb] at e
    omega

end ErdosStraus.GcdProfile
