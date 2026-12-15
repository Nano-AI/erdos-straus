module

public import ErdosStraus.PointwiseCount
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integer-power statements of the pointwise estimate. The quantifier over
arbitrary k allows an arbitrarily small exponent loss. No constants depend
on the numerator or denominator.
-/
public section
noncomputable section
namespace ErdosStraus.Pointwise
variable {m n k : ℕ}

/-- A fixed power of the divisor envelope is bounded by a constant times n. -/
theorem height_power (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, envelope (height n)^k ≤ C*n := by
  let j := k*5
  let C := (j^j)^(2^j)*36
  refine ⟨C,fun n => ?_⟩
  apply (Nat.pow_le_pow_iff_left (n := 5) (by decide)).mp
  calc
    _ = envelope (height n)^j := (pow_mul _ _ _).symm
    _ ≤ (j^j)^(2^j)*height n := envelope_pow_le (Nat.mul_pos hk (by decide)) _
    _ = C*n^5 := by unfold C height; ring
    _ ≤ C^5*n^5 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = _ := (mul_pow _ _ _).symm

/-- A universal lower and upper bound on the smallest denominator. -/
theorem first_bounds {t : Triple} (hn : 0 < n) (ht : t ∈ solutions m n) :
    n < m*t.1 ∧ m*t.1 ≤ 3*n := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨hx,xy,yz,e⟩ := ht
  change n < m*x ∧ m*x ≤ 3*n
  have hy := hx.trans_le xy
  have hz := hy.trans_le yz
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := y*z)
    rw [← mul_assoc (m*x),e]
    apply Nat.mul_lt_mul_of_pos_left _ hn
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hx hz) |>.trans_le (Nat.le_add_right _ _)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hz)
    calc
      _ = m*x*y*z := by ring
      _ = _ := e
      _ ≤ n*(y*z+y*z+y*z) := Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right z xy) _)
          (Nat.mul_le_mul xy yz))
      _ = _ := by ring

/-- Scaling the numerator and target denominator by the same positive
integer does not change the solution set. -/
theorem solutions_scale {g : ℕ} (hg : 0 < g) :
    solutions (g*m) (g*n) = solutions m n := by
  ext ⟨x,y,z⟩
  simp only [solutions,Set.mem_ofPred_eq]
  rw [show g*m*x*y*z = g*(m*x*y*z) by ring, mul_assoc g n]
  simp only [Nat.mul_right_inj hg.ne']

theorem reduction (hm : 0 < m) (hn : 0 < n) :
    ∃ g a b : ℕ, 0 < g ∧ 0 < a ∧ 0 < b ∧ a.Coprime b ∧ m = g*a ∧ n = g*b := by
  let g := Nat.gcd m n
  have hg := Nat.gcd_pos_of_pos_left n hm
  have em : g*(m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have en : g*(n/g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  exact ⟨g,m/g,n/g,hg,Nat.pos_of_mul_pos_left (em.symm ▸ hm : 0 < g*(m/g)),
    Nat.pos_of_mul_pos_left (en.symm ▸ hn : 0 < g*(n/g)),
    Nat.coprime_div_gcd_div_gcd hg,em.symm,en.symm⟩

@[expose] def cutoff (m n : ℕ) := Nat.sqrt (32*n/m) + 1

theorem cutoff_lower (hm : 0 < m) (n : ℕ) : 32*n ≤ m*cutoff m n^2 := by
  rw [mul_comm m]
  exact ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_sqrt' _)).le

theorem cutoff_upper (h : m ≤ 3*n) : m*(cutoff m n+1)^2 ≤ 172*n := by
  let a := Nat.sqrt (32*n/m)
  have w : (a+1+1)^2 ≤ 5*a^2+4 := by
    have e : a ≤ a^2 := Nat.le_self_pow (by decide) _
    rw [show (a+1+1)^2 = a^2+4*a+4 by ring]
    omega
  have d : m*a^2 ≤ 32*n :=
    (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans (Nat.mul_div_le _ _)
  calc
    _ ≤ m*(5*a^2+4) := Nat.mul_le_mul_left _ w
    _ = 5*(m*a^2)+4*m := by ring
    _ ≤ 5*(32*n)+4*(3*n) := Nat.add_le_add (Nat.mul_le_mul_left _ d) (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

theorem finite_solutions (hm : 0 < m) (hn : 0 < n) : (solutions m n).Finite := by
  obtain ⟨g,a,b,hg,ha,hb,co,em,en⟩ := reduction hm hn
  rw [em,en,solutions_scale hg]
  exact (count_le ha hb co (.inl (cutoff_lower ha b))).1

theorem square_reduced (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) :
    m*(count m n)^2 ≤ 172*28^2*n*envelope (height n)^12 := by
  by_cases h : m ≤ 3*n
  · have H := (count_le hm hn co (.inl (cutoff_lower hm n))).2
    have b : count m n ≤ 28*(cutoff m n+1)*envelope (height n)^6 := by
      refine H.trans ?_
      have e := Nat.pow_le_pow_left (divisors_le_envelope (le_height n)) 3
      calc
        _ ≤ 28*(cutoff m n+1)*envelope (height n)^3*envelope (height n)^3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
        _ = _ := by ring
    calc
      _ ≤ m*(28*(cutoff m n+1)*envelope (height n)^6)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2)
      _ = (m*(cutoff m n+1)^2)*(28^2*envelope (height n)^12) := by ring
      _ ≤ 172*n*(28^2*envelope (height n)^12) :=
        Nat.mul_le_mul_right _ (cutoff_upper h)
      _ = _ := by ring
  · have empty : solutions m n = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro t ht
      exact h ((Nat.le_mul_of_pos_right _ ht.1).trans (first_bounds hn ht).2)
    simp [count,empty]

/-- For every positive k, the k-th power of m times the squared number
of solutions is O(n^(k+1)), uniformly in m. No coprimality is assumed. -/
theorem square_root_bound (hk : 0 < k) :
    ∃ C : ℕ, ∀ m n : ℕ, 0 < m → 0 < n → (m * count m n^2)^k ≤ C*n^(k+1) := by
  obtain ⟨C,hC⟩ := height_power (Nat.mul_pos (by decide : 0 < 12) hk)
  refine ⟨(172*28^2)^k*C,?_⟩
  intro m n hm hn
  obtain ⟨g,a,b,hg,ha,hb,co,em,en⟩ := reduction hm hn
  have sc : count m n = count a b := by unfold count; rw [em,en,solutions_scale hg]
  rw [sc,em,en,mul_assoc]
  calc
    _ ≤ (g*(172*28^2*b*envelope (height b)^12))^k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (square_reduced ha hb co)) _
    _ = (172*28^2)^k*(g*b)^k*(envelope (height b)^(12*k)) := by
      rw [pow_mul]; ring
    _ ≤ (172*28^2)^k*(g*b)^k*(C*(g*b)) :=
      Nat.mul_le_mul_left _ ((hC b).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hg)))
    _ = _ := by ring

end ErdosStraus.Pointwise
