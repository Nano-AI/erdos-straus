module

public import ErdosStraus.MixedCRT
public import ErdosStraus.PlacementEquation
public import ErdosStraus.Tower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A supporting row for an active test. Each row carries its three
multipliers after stripping the prime. For either type the common
factor is obtained by evaluating an affine form and dividing by 4t.
The Boolean argument is true for Type II.
-/
public section
namespace ErdosStraus.Mixed
open Placement
open Tower (Column)

structure Atom where
  a : ℕ
  b : ℕ
  c : ℕ
  h : ℕ

namespace Atom
variable {d e : Atom} {t p n m : ℕ} {i j : Column} {v w : Bool}

structure Valid (d : Atom) (t : ℕ) : Prop where
  shape : Shape d.a d.b d.c
  prod : d.b*d.c = t
  sum : d.b+d.c = d.a*d.h
  big : 1 < d.h
  ab : d.a ≠ d.b
  ac : d.a ≠ d.c
  bc : d.b ≠ d.c

@[expose] def weight (d : Atom) : Column → ℕ
  | .a => d.b*d.c
  | .b => d.a*d.c
  | .c => d.a*d.b

@[expose] def slope (d : Atom) (v : Bool) := if v then 1 else d.h
@[expose] def offset (d : Atom) (v : Bool) := if v then d.h else 1
@[expose] def form (d : Atom) (p : ℕ) (v : Bool) := p*d.slope v + d.offset v

@[expose] def scale (d : Atom) (p : ℕ) (v : Bool) := d.form p v / (4*(d.b*d.c))
@[expose] def row (d : Atom) (p : ℕ) (v : Bool) : Tower.Row :=
  let g := d.scale p v
  ⟨g*d.b*d.c,g*d.a*d.c,g*d.a*d.b⟩

theorem entry (d : Atom) (p : ℕ) (v : Bool) (i : Column) :
    (d.row p v).entry i = d.scale p v * d.weight i := by
  cases i <;> simp [row,Tower.Row.entry,weight,mul_assoc]

theorem form_two (d : Atom) (p : ℕ) : d.form p true = p+d.h := by
  simp [form,slope,offset]

theorem form_one (d : Atom) (p : ℕ) : d.form p false = 1+p*d.h := by
  simp [form,slope,offset,add_comm]

theorem positive (s : d.Valid t) : 0 < t :=
  s.prod ▸ Nat.mul_pos s.shape.pb s.shape.pc

theorem weight_pos (s : d.Valid t) (i : Column) : 0 < d.weight i := by
  have ⟨pa,pb,pc,_,_⟩ := s.shape
  cases i <;> simp only [weight] <;> positivity

theorem offset_pos (s : d.Valid t) (v : Bool) : 0 < d.offset v := by
  have := s.big
  cases v <;> simp [offset]; omega

theorem weight_le (s : d.Valid t) (i : Column) : d.weight i ≤ (t+1)^2 := by
  have bound := s.shape.bound
  rw [s.prod] at bound
  have le := Nat.le_of_dvd (Nat.add_pos_left s.shape.pb _) s.shape.div
  rw [pow_two]
  cases i <;> simp only [weight] <;> apply Nat.mul_le_mul <;> omega

theorem offset_le (s : d.Valid t) (v : Bool) : d.offset v ≤ t+1 := by
  have le := (s.shape.small s.sum).2
  rw [s.prod] at le
  cases v <;> simp [offset,le]

theorem injective (s : d.Valid t) : Function.Injective d.weight := by
  intro i j eq
  have ⟨pa,pb,pc,_,_⟩ := s.shape
  have h₁ : d.b*d.c ≠ d.a*d.c :=
    fun h => s.ab (Nat.eq_of_mul_eq_mul_right pc h.symm)
  have h₂ : d.b*d.c ≠ d.a*d.b := by
    rw [mul_comm d.b]
    exact fun h => s.ac (Nat.eq_of_mul_eq_mul_right pb h.symm)
  have h₃ : d.a*d.c ≠ d.a*d.b :=
    fun h => s.bc (Nat.eq_of_mul_eq_mul_left pa h.symm)
  cases i <;> cases j <;> first | rfl | (simp only [weight] at eq; omega)

structure Active (d : Atom) (p t : ℕ) (v : Bool) : Prop extends d.Valid t where
  hit : 4*t ∣ d.form p v

theorem scale_eq (s : d.Active p t v) : 4*t*d.scale p v = d.form p v := by
  unfold scale
  rw [s.prod,Nat.mul_div_cancel' s.hit]

theorem scale_pos (s : d.Active p t v) : 0 < d.scale p v :=
  Nat.pos_of_mul_pos_left (show 0 < 4*t*d.scale p v by
    rw [scale_eq s]; exact Nat.add_pos_right _ (offset_pos s.toValid v))

theorem evaluate (s : d.Active p t v) (i : Column) :
    4*t*(d.row p v).entry i = d.form p v * d.weight i := by
  rw [entry,← mul_assoc,scale_eq s]

theorem column_unique (s : d.Active p t v)
    (eq : (d.row p v).entry i = (d.row p v).entry j) : i = j := by
  rw [entry,entry] at eq
  exact injective s.toValid (Nat.eq_of_mul_eq_mul_left (scale_pos s) eq)

end Atom

/-- The row records exactly which product supports the solution and
which entries receive a factor of p. -/
structure Realizes (p t : ℕ) (v : Bool) (r : Tower.Row) : Prop where
  factors : ∃ g a b c : ℕ, 0 < g ∧ Shape a b c ∧ b*c = t ∧ r = ⟨g*b*c,g*a*c,g*a*b⟩
  free : ∀ i, p.Coprime (r.entry i)
  two : v = true → Coordinate.Represents p r.a (p*r.b) (p*r.c)
  one : v = false → Coordinate.Represents p (p*r.a) r.b r.c

namespace Atom
variable {d : Atom} {t p : ℕ} {v : Bool}

theorem represents (hp : 0 < p) (s : d.Active p t v)
    (free : ∀ i, p.Coprime ((d.row p v).entry i)) : Realizes p t v (d.row p v) := by
  refine ⟨⟨d.scale p v,d.a,d.b,d.c,scale_pos s,s.shape,s.prod,rfl⟩,free,?_,?_⟩
  · intro hv; subst v
    refine two_rep hp s.shape (scale_pos s) ?_
    have g := scale_eq s
    rw [form_two] at g
    calc
      _ = 4*t*d.scale p true*d.a := by rw [← s.prod]; ring
      _ = _ := by rw [g,s.sum]; ring
  · intro hv; subst v
    refine one_rep hp s.shape (scale_pos s) ?_
    have g := scale_eq s
    rw [form_one] at g
    calc
      _ = 4*t*d.scale p false*d.a := by rw [← s.prod]; ring
      _ = _ := by rw [g,s.sum]; ring

end Atom
end ErdosStraus.Mixed
