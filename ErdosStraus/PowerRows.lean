module

public import ErdosStraus.PowerCores

/-!
The two reduced cores of a constructed row recover its exponent and k.
Consequently a choice of different k's at each exponent suffices for
simultaneous disjointness, even after deleting the primes of the base.
-/
public section
namespace ErdosStraus.Powers
variable {b h A C E n j : ℕ}
namespace Choice
variable (r : Choice b h A C E n) (s : Choice b h A C E j)

@[expose] def row : Row (b^h) (C*A) ((b^h)^n) where
  x := r.a
  y := r.L*r.f
  z := r.P*r.f
  pos := r.a_pos
  xy := by
    have lt := r.base.trans_le (Nat.le_of_dvd r.L_pos r.left)
    have pos := Nat.mul_pos r.a_pos r.c_pos
    exact (Nat.le_mul_of_pos_right r.a r.c_pos).trans_lt
      (by simpa only [one_mul,f] using Nat.mul_lt_mul_of_pos_right lt pos)
  yz := by
    have lt := r.base.trans_le (Nat.le_of_dvd (by have := r.base; positivity) r.b_div)
    exact Nat.mul_lt_mul_of_pos_right (by
      rw [r.split]; simpa using Nat.mul_lt_mul_of_pos_left lt r.L_pos)
      (Nat.mul_pos r.a_pos r.c_pos)
  cop := r.cop_a.pow_left h
  eq := by
    rw [r.value]
    calc
      _ = C*(A*r.a)*(r.L*r.P*r.f*r.f) := by ring
      _ = C*r.P*(r.L*r.f*(r.P*r.f))+C*r.L*r.P*r.f*(r.a*(r.k*r.c)) := by
        rw [r.sum]; unfold f; ring
      _ = _ := by rw [r.product,r.split]; ring

theorem cores {u : ℕ} (mem : r.row.entry u) :
    Core (b^h) u r.a ∨ Core (b^h) u r.f := by
  rcases mem with rfl|rfl|rfl
  · exact .inl ⟨r.cop_a.pow_left h,dvd_refl _,0,dvd_mul_right _ _⟩
  have dv : r.L ∣ (b^h)^n := by
    rw [r.value,r.split]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · right
    refine ⟨r.cop_f.pow_left h,dvd_mul_left _ _,n,?_⟩
    change r.L*r.f ∣ _
    rw [mul_comm]
    exact Nat.mul_dvd_mul_left _ dv
  · right
    refine ⟨r.cop_f.pow_left h,dvd_mul_left _ _,n,?_⟩
    change r.P*r.f ∣ _
    rw [mul_comm,r.value]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)

theorem recover {u v : ℕ} (hu : r.row.entry u) (hv : s.row.entry v)
    (eq : SameCore (b^h) u v) : n = j ∧ r.k = s.k := by
  rcases r.cores hu with a|a <;> rcases s.cores hv with d|d
  · exact r.recover_a s (eq.eq a d)
  · exact (r.mixed s (eq.eq a d)).elim
  · exact (s.mixed r (eq.eq a d).symm).elim
  · exact r.recover_f s (eq.eq a d)

end Choice

theorem across_of_choices {K : ℕ → ℕ} {n₀ : ℕ}
    (all : ∀ n : ℕ, n₀ ≤ n →
      ∃ R : Fin (K n) → Choice b h A C E n, Function.Injective (fun i => (R i).k)) :
    Across (b^h) (C*A) K := by
  choose R inj using all
  refine ⟨n₀,fun n hn i => (R n hn i).row,?_⟩
  intro n j hn hj i l diff u v hu hv same
  obtain ⟨rfl,eq⟩ := (R n hn i).recover (R j hj l) hu hv same
  exact diff.resolve_left (by simp) (congrArg Fin.val (inj n hn eq))

end ErdosStraus.Powers
