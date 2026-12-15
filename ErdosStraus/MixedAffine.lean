module

public import ErdosStraus.MixedAtom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two affine functions with small coefficients can agree at a large
positive integer only if their slopes and offsets both agree. The ratio
of those two coefficients determines the type and the shift.
-/
public section
namespace ErdosStraus.Mixed.Atom
open Tower (Column)
variable {d e : Atom} {n m p T : ℕ} {i j : Column} {v w : Bool}

private theorem small (s : d.Valid n) (h : n ≤ T) (g : m ≤ T) (v : Bool) (i : Column) :
    d.offset v * (d.weight i * m) ≤ (T+1)^4 := by
  have le := Nat.succ_le_succ h
  calc
    _ ≤ (T+1)*((T+1)^2*(T+1)) := Nat.mul_le_mul ((offset_le s v).trans le)
      (Nat.mul_le_mul ((weight_le s i).trans (Nat.pow_le_pow_left le 2)) (by omega))
    _ = _ := by ring

theorem free (hp : p.Prime) (s : d.Active p n v) (h : n ≤ T) (large : (T+1)^4 < p)
    (i : Column) : p.Coprime ((d.row p v).entry i) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro dv
  have z := dvd_mul_of_dvd_right dv (4*n)
  rw [evaluate s,form,add_mul,mul_assoc] at z
  have a := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr z
  have lo := Nat.mul_pos (offset_pos s.toValid v) (weight_pos s.toValid i)
  have hi := small s.toValid h (show 1 ≤ T by have := positive s.toValid; omega) v i
  rw [mul_one] at hi
  exact Nat.not_dvd_of_pos_of_lt lo (hi.trans_lt large) a

private theorem affine {A B C D : ℕ} (hp : 0 < p) (hb : B < p) (hd : D < p)
    (eq : p*A+B = p*C+D) : A = C ∧ B = D := by
  have co := ((dvd_mul_right p A).modEq_zero_nat.add_right B).symm
  rw [eq] at co
  have off := co.trans ((dvd_mul_right p C).modEq_zero_nat.add_right D)
  rw [zero_add,zero_add] at off
  obtain rfl := off.eq_of_lt_of_lt hb hd
  exact ⟨Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel eq),rfl⟩

private theorem recover (s : d.Valid n) (r : e.Valid m)
    (eq : d.slope v * e.offset w = d.offset v * e.slope w) :
    v = w ∧ d.h = e.h := by
  have bd := s.big
  have be := r.big
  have big : 1 < d.h*e.h :=
    bd.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  cases v <;> cases w <;> simp [slope,offset] at eq ⊢ <;> omega

theorem separate (s : d.Active p n v) (r : e.Active p m w) (hn : n ≤ T) (hm : m ≤ T)
    (large : (T+1)^4 < p) (eq : (d.row p v).entry i = (e.row p w).entry j) :
    v = w ∧ d.h = e.h := by
  have hit : d.form p v * (d.weight i*m) = e.form p w * (e.weight j*n) := by
    rw [← mul_assoc,← mul_assoc (e.form p w),← evaluate s,← evaluate r,eq]
    ring
  rw [form,form,add_mul,add_mul, mul_assoc p,mul_assoc p] at hit
  have ⟨u,b⟩ := affine (Nat.zero_lt_of_lt large)
    ((small s.toValid hn hm v i).trans_lt large)
    ((small r.toValid hm hn w j).trans_lt large) hit
  apply recover s.toValid r.toValid
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (weight_pos s.toValid i) (positive r.toValid))
  calc
    _ = d.slope v*(d.weight i*m)*e.offset w := by ring
    _ = e.offset w*(e.weight j*n)*e.slope w := by rw [u]; ring
    _ = _ := by rw [← b]; ring

theorem realized (hp : p.Prime) (s : d.Active p n v) (h : n ≤ T) (large : (T+1)^4 < p) :
    Realizes p n v (d.row p v) := represents hp.pos s (free hp s h large)

end ErdosStraus.Mixed.Atom
