module

public import ErdosStraus.PointwisePower
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The first row of an ordered listing can encode every divisor of an
input integer, even at the fixed numerator four. These are exact set
identities. No assumption on the cost of computing the list is used.
-/
public section
namespace ErdosStraus.Pointwise
variable {m n k d y z N : ℕ}

/-- If mk = n+1, removing the first term 1/k leaves exactly 1/(nk). -/
theorem first_row_iff (hn : 0 < n) (h : m*k = n+1) :
    (k,y,z) ∈ solutions m n ↔
      ∃ d e : ℕ, 0 < d ∧ d ≤ e ∧ d*e = (n*k)^2 ∧ y = n*k+d ∧ z = n*k+e := by
  have hk := Nat.pos_of_mul_pos_left (show 0 < m*k by omega)
  have hk' := Nat.le_mul_of_pos_left k hn
  have eq : m*k*y*z = n*(y*z+k*z+k*y) ↔ y*z = n*k*z+n*k*y := by
    rw [h,show (n+1)*y*z = n*(y*z)+y*z by ring,
      show n*(y*z+k*z+k*y) = n*(y*z)+(n*k*z+n*k*y) by ring]
    exact Nat.add_left_cancel_iff
  constructor
  · rintro ⟨_,hky,hyz,f⟩
    change k ≤ y at hky
    change y ≤ z at hyz
    have g := eq.mp f
    have big : n*k < y := by
      apply Nat.lt_of_mul_lt_mul_right (a := z)
      rw [g]
      exact Nat.lt_add_of_pos_right (by have := hk.trans_le hky; positivity)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le big.le
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (big.le.trans hyz)
    refine ⟨d,e,by omega,by omega,?_,rfl,rfl⟩
    ring_nf at g ⊢
    omega
  · rintro ⟨d,e,_,de,f,rfl,rfl⟩
    refine ⟨hk,show k ≤ n*k+d by omega,show n*k+d ≤ n*k+e by omega,eq.mpr ?_⟩
    ring_nf at f ⊢
    omega

/-- The second denominator minus nk ranges over the small divisors of
(nk)², including nk itself for equal final denominators. -/
theorem first_row_offsets (hn : 0 < n) (h : m*k = n+1) :
    (∃ z, (k,n*k+d,z) ∈ solutions m n) ↔ d ∣ (n*k)^2 ∧ d ≤ n*k := by
  have hk := Nat.pos_of_mul_pos_left (show 0 < m*k by omega)
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,b,_,ab,f,g,_⟩ := (first_row_iff hn h).mp hz
    have : d = a := Nat.add_left_cancel g
    subst a
    refine ⟨⟨b,f.symm⟩,Nat.mul_self_le_mul_self_iff.mp ?_⟩
    rw [← pow_two (n*k),← f]
    exact Nat.mul_le_mul_left d ab
  · rintro ⟨⟨e,f⟩,de⟩
    have hd := Nat.pos_of_mul_pos_right (show 0 < d*e by rw [← f]; positivity)
    have le : d ≤ e := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [← f,pow_two]
      exact Nat.mul_self_le_mul_self_iff.mpr de
    exact ⟨_,(first_row_iff hn h).mpr ⟨d,e,hd,le,f.symm,rfl,rfl⟩⟩

/-- No offset can occur twice in the row. -/
theorem first_row_unique (hn : 0 < n) (h : m*k = n+1) {w : ℕ}
    (hz : (k,y,z) ∈ solutions m n) (hw : (k,y,w) ∈ solutions m n) : z = w := by
  obtain ⟨d,e,hd,_,f,g,rfl⟩ := (first_row_iff hn h).mp hz
  obtain ⟨a,b,_,_,q,r,rfl⟩ := (first_row_iff hn h).mp hw
  have : a = d := Nat.add_left_cancel (r.symm.trans g)
  subst a
  rw [Nat.eq_of_mul_eq_mul_left hd (f.trans q.symm)]

/-- At most τ((nk)²) rows must be inspected in the initial block of a
lexicographic listing. -/
theorem first_row_count (hn : 0 < n) (h : m*k = n+1) :
    {u : ℕ × ℕ | (k,u) ∈ solutions m n}.ncard ≤ ((n*k)^2).divisors.card := by
  let S := {u : ℕ × ℕ | (k,u) ∈ solutions m n}
  let f : ℕ × ℕ → ℕ := fun u => u.1 - n*k
  have hk := Nat.pos_of_mul_pos_left (show 0 < m*k by omega)
  have maps : Set.MapsTo f S (↑((n*k)^2).divisors : Set ℕ) := by
    rintro ⟨y,z⟩ hz
    obtain ⟨d,e,_,_,q,rfl,_⟩ := (first_row_iff hn h).mp hz
    rw [Finset.mem_coe,Nat.mem_divisors]
    exact ⟨by simpa [f] using (show d ∣ (n*k)^2 from ⟨e,q.symm⟩),by positivity⟩
  have inj : Set.InjOn f S := by
    rintro ⟨y,z⟩ hz ⟨v,w⟩ hw eq
    obtain ⟨d,_,_,_,_,rfl,_⟩ := (first_row_iff hn h).mp hz
    obtain ⟨a,_,_,_,_,rfl,_⟩ := (first_row_iff hn h).mp hw
    have : d = a := by simpa [f] using eq
    subst a
    exact Prod.ext rfl (first_row_unique hn h hz hw)
  simpa only [Set.ncard_coe_finset] using
    Set.ncard_le_ncard_of_injOn f maps inj (Finset.finite_toSet _)

/-- Filtering the first row by divisibility in N recovers the complete
divisor set of each positive N dividing n. -/
theorem first_row_divisors (hn : 0 < n) (h : m*k = n+1) (div : N ∣ n) :
    {d : ℕ | d ∣ N ∧ ∃ z, (k,n*k+d,z) ∈ solutions m n} = {d : ℕ | d ∣ N} := by
  ext d
  constructor
  · exact fun h => h.1
  · intro dd
    have hk := Nat.pos_of_mul_pos_left (show 0 < m*k by omega)
    have dn : d ∣ n*k := dvd_trans (dvd_trans dd div) (dvd_mul_right _ _)
    exact ⟨dd,(first_row_offsets hn h).mpr
      ⟨dvd_pow dn (by decide),Nat.le_of_dvd (Nat.mul_pos hn hk) dn⟩⟩

theorem first_row_least (hn : 0 < n) (h : m*k = n+1) :
    IsLeast {x : ℕ | ∃ y z, (x,y,z) ∈ solutions m n} k := by
  have hk := Nat.pos_of_mul_pos_left (show 0 < m*k by omega)
  have hm := Nat.pos_of_mul_pos_right (show 0 < m*k by omega)
  refine ⟨⟨n*k+1,(first_row_offsets hn h).mpr ⟨one_dvd _,Nat.mul_pos hn hk⟩⟩,?_⟩
  rintro x ⟨y,z,t⟩
  have g : n < m*x := (first_bounds hn t).1
  exact Nat.le_of_mul_le_mul_left (by omega : m*k ≤ m*x) hm

/-- Among the offsets dividing N and exceeding one, the first is its
least prime factor. -/
theorem first_row_minFac (hN : 1 < N) (hn : 0 < n) (h : m*k = n+1) (div : N ∣ n) :
    IsLeast {d : ℕ | 1 < d ∧ d ∣ N ∧ ∃ z, (k,n*k+d,z) ∈ solutions m n} N.minFac := by
  have hf := first_row_divisors hn h div
  have g : N.minFac ∈ {d : ℕ | d ∣ N ∧ ∃ z, (k,n*k+d,z) ∈ solutions m n} := by
    rw [hf]
    exact Nat.minFac_dvd N
  exact ⟨⟨(Nat.minFac_prime hN.ne').one_lt,g⟩,
    fun _ hd => Nat.minFac_le_of_dvd hd.1 hd.2.1⟩

/-- For every odd N greater than one, a single 4/n listing with
n = N or 3N, n ≡ 3 (mod 4), suffices. Only the first row is needed. -/
theorem factor_from_four (hN : 1 < N) (odd : N%2 = 1) :
    ∃ n k : ℕ, (n = N ∨ n = 3*N) ∧ 4*k = n+1 ∧
      IsLeast {x : ℕ | ∃ y z, (x,y,z) ∈ solutions 4 n} k ∧
      {d : ℕ | d ∣ N ∧ ∃ z, (k,n*k+d,z) ∈ solutions 4 n} = {d : ℕ | d ∣ N} ∧
      IsLeast {d : ℕ | 1 < d ∧ d ∣ N ∧ ∃ z, (k,n*k+d,z) ∈ solutions 4 n} N.minFac := by
  have ex : ∃ n, (n = N ∨ n = 3*N) ∧ n%4 = 3 ∧ N ∣ n := by
    by_cases r : N%4 = 3
    · exact ⟨N,Or.inl rfl,r,dvd_refl _⟩
    · exact ⟨3*N,Or.inr rfl,by omega,dvd_mul_left _ _⟩
  obtain ⟨n,choice,r,div⟩ := ex
  have hn : 0 < n := by omega
  have h : 4*((n+1)/4) = n+1 := by omega
  exact ⟨n,_,choice,h,first_row_least hn h,first_row_divisors hn h div,
    first_row_minFac hN hn h div⟩

end ErdosStraus.Pointwise
