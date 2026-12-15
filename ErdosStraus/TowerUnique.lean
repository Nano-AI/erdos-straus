module

public import ErdosStraus.TowerRecover

/-!
All three p-free parts distinguish the chosen rows, also across the
different numerators and exponents in a family.
-/
public section
namespace ErdosStraus.Tower.Choice
variable {p n N L v s t : ℕ} (d e : Choice p L v n)

private theorem different (ps : 0 < s) (ls : s ≤ L) (pt : 0 < t) (lt : t ≤ L) :
    s*d.row.b ≠ t*e.row.c := by
  intro eq
  rw [← e.data.ratio,← mul_assoc] at eq
  have h := (d.recover_b e ps (ls.trans (Nat.le_mul_of_pos_left _ (d.pos.trans d.wide)))
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ lt) eq).1
  have := Nat.le_mul_of_pos_left v pt
  have := d.wide
  omega

private theorem recover_c (ps : 0 < s) (ls : s ≤ L) (lt : t ≤ L)
    (eq : s*d.row.c = t*e.row.c) : s = t ∧ d.q = e.q := by
  rw [← d.data.ratio,← e.data.ratio,mul_left_comm s,mul_left_comm t] at eq
  have hv := d.pos.trans d.wide
  have small := Nat.le_mul_of_pos_left L hv
  exact d.recover_b e ps (ls.trans small) (lt.trans small) (Nat.eq_of_mul_eq_mul_left hv eq)

theorem same_power (ps : 0 < s) (ls : s ≤ L) (pt : 0 < t) (lt : t ≤ L)
    {j k : Column} (eq : (d.row.scale s).entry j = (e.row.scale t).entry k) :
    s = t ∧ d.q = e.q ∧ j = k := by
  have small := Nat.le_mul_of_pos_left L (d.pos.trans d.wide)
  cases j <;> cases k
  · exact ⟨(d.recover_a e ps ls lt eq).1,(d.recover_a e ps ls lt eq).2,rfl⟩
  · exact ((d.separate e ls pt).1.ne eq).elim
  · exact ((d.separate e ls pt).2.ne eq).elim
  · exact ((e.separate d lt ps).1.ne eq.symm).elim
  · obtain ⟨st,qe⟩ := d.recover_b e ps (ls.trans small) (lt.trans small) eq
    exact ⟨st,qe,rfl⟩
  · exact (d.different e ps ls pt lt eq).elim
  · exact ((e.separate d lt ps).2.ne eq.symm).elim
  · exact (e.different d pt lt ps ls eq.symm).elim
  · obtain ⟨st,qe⟩ := d.recover_c e ps ls lt eq
    exact ⟨st,qe,rfl⟩

theorem recover (f : Choice p L v N) (ps : 0 < s) (ls : s ≤ L) (pt : 0 < t) (lt : t ≤ L)
    {j k : Column} (eq : (d.row.scale s).entry j = (f.row.scale t).entry k) :
    s = t ∧ n = N ∧ d.q = f.q ∧ j = k := by
  rcases lt_trichotomy n N with l | same | g
  · exact ((d.earlier f l ls pt j k).ne eq).elim
  · subst N
    obtain ⟨st,qe,jk⟩ := d.same_power f ps ls pt lt eq
    exact ⟨st,rfl,qe,jk⟩
  · exact ((f.earlier d g lt ps k j).ne eq.symm).elim

end ErdosStraus.Tower.Choice
