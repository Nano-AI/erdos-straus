module

public import ErdosStraus

/-! Exact counterexample criterion, including repeats. This result has no
primality or small-shift hypothesis and no empirical search cutoff. -/
public section
namespace ErdosStraus

theorem sorted_solution {n : ℕ} (h : Solvable n) :
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4*x*y*z = n*(y*z+x*z+x*y) := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  have swap {u v w : ℕ} (h : 4*u*v*w = n*(v*w+u*w+u*v)) :
      4*v*u*w = n*(u*w+v*w+v*u) := by
    rw [mul_right_comm 4 v u,h,add_comm (v*w),mul_comm u v]
  have rot {u v w : ℕ} (h : 4*u*v*w = n*(v*w+u*w+u*v)) :
      4*v*w*u = n*(w*u+v*u+v*w) := by
    calc
      _ = 4*u*v*w := by ring
      _ = _ := by rw [h]; ring
  rcases le_total x y with xy | yx
  · rcases le_total y z with yz | zy
    · exact ⟨x,y,z,hx,xy,yz,eq⟩
    rcases le_total x z with xz | zx
    · exact ⟨x,z,y,hx,xz,zy,rot (swap eq)⟩
    · exact ⟨z,x,y,hz,zx,xy,rot (rot eq)⟩
  · rcases le_total x z with xz | zx
    · exact ⟨y,x,z,hy,yx,xz,swap eq⟩
    rcases le_total y z with yz | zy
    · exact ⟨y,z,x,hy,yz,zx,rot eq⟩
    · exact ⟨z,y,x,hz,zy,yx,swap (rot eq)⟩

/-- Bounds on the smallest denominator of a specific ordered solution. -/
theorem sorted_first_bounds {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z) (eq : 4*x*y*z = n*(y*z+x*z+x*y)) :
    n < 4*x ∧ 4*x ≤ 3*n := by
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  have rem : 4*x*(y*z) = n*(y*z+x*z+x*y) := by rw [← mul_assoc,eq]
  have lo : n < 4*x := Nat.lt_of_mul_lt_mul_right (a := y*z) (by
    rw [rem]
    apply Nat.mul_lt_mul_of_pos_left _ hn
    have := Nat.mul_pos hx hz
    omega)
  have hi : 4*x ≤ 3*n := Nat.le_of_mul_le_mul_right (by
    rw [rem,show 3*n*(y*z) = n*(3*(y*z)) by ring]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_right z hxy
    have := Nat.mul_le_mul_left x hyz
    omega) (Nat.mul_pos hy hz)
  exact ⟨lo,hi⟩

/-- The inequalities make this a finite search. For each eligible pair
the last denominator is forced to be n*x*y / ((4*x-n)*y-n*x). -/
theorem solvable_iff_bounded {n : ℕ} (hn : 0 < n) :
    Solvable n ↔ ∃ x y : ℕ, n < 4*x ∧ 4*x ≤ 3*n ∧ x ≤ y ∧
      n*x < (4*x-n)*y ∧ (4*x-n)*y ≤ 2*(n*x) ∧ ((4*x-n)*y-n*x) ∣ n*x*y := by
  constructor
  · intro h
    obtain ⟨x,y,z,hx,hxy,hyz,eq⟩ := sorted_solution h
    have hy := hx.trans_le hxy
    have hz := hy.trans_le hyz
    obtain ⟨lo,hi⟩ := sorted_first_bounds hn hx hxy hyz eq
    have curve := slice_equation (a := 4*x-n) (by omega) eq
    have low : n*x < (4*x-n)*y := Nat.lt_of_mul_lt_mul_right (a := z) (by
      rw [curve]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hn hx))
    have high : (4*x-n)*y ≤ 2*(n*x) := Nat.le_of_mul_le_mul_right (by
      rw [curve, show 2*(n*x)*z = n*x*(z+z) by ring]
      exact Nat.mul_le_mul_left _ (by omega)) hz
    refine ⟨x,y,lo,hi,hxy,low,high,z,?_⟩
    rw [Nat.sub_mul,curve,mul_add]
    omega
  · rintro ⟨x,y,lo,_,xy,lower,_,z,hz⟩
    have hx : 0 < x := by omega
    have hy := hx.trans_le xy
    have pos := Nat.mul_pos (Nat.mul_pos hn hx) hy
    have hzp : 0 < z := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hz; omega)
    have curve : (4*x-n)*y*z = n*x*(y+z) := by
      rw [mul_add,hz,← add_mul, Nat.sub_add_cancel lower.le]
    refine ⟨x,y,z,hx,hy,hzp,?_⟩
    rw [show 4*x = n+(4*x-n) by omega, add_mul, add_mul, curve]
    ring

/-- A failed heuristic search is insufficient. All bounded pairs must fail. -/
theorem counterexample_iff {n : ℕ} (hn : 2 ≤ n) :
    ¬ Solvable n ↔ ∀ x y : ℕ, n < 4*x → 4*x ≤ 3*n → x ≤ y →
      n*x < (4*x-n)*y → (4*x-n)*y ≤ 2*(n*x) → ¬ ((4*x-n)*y-n*x) ∣ n*x*y := by
  rw [solvable_iff_bounded (by omega : 0 < n)]
  constructor
  · exact fun h x y a b c d e f => h ⟨x,y,a,b,c,d,e,f⟩
  · rintro h ⟨x,y,a,b,c,d,e,f⟩
    exact h x y a b c d e f

end ErdosStraus
