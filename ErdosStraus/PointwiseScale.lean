module

public import ErdosStraus.PointwisePower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Compression across numerators for three unit fractions, following the
scaling identity (1.3) in Xiyu Hu, *Counting Egyptian fractions over all
numerators via a truncated Vojta inequality*, hexagon:2612.02171v1.
Only the elementary scaling bijection is used.
-/
public section
noncomputable section
namespace ErdosStraus.Pointwise
variable {m n k : ℕ}

/-- Pairs of a positive numerator and a sorted solution at denominator n. -/
@[expose] def allSolutions (n : ℕ) : Set (ℕ × Triple) :=
  {u | 0 < u.1 ∧ u.2 ∈ solutions u.1 n}

@[expose] def allCount (n : ℕ) := (allSolutions n).ncard

@[expose] def marked (n : ℕ) : Set (Triple × ℕ) :=
  {u | u.1 ∈ solutions 1 n ∧ u.2 ∣ Nat.gcd u.1.1 (Nat.gcd u.1.2.1 u.1.2.2)}

@[expose] def scale (u : ℕ × Triple) : Triple × ℕ :=
  ((u.1*u.2.1,u.1*u.2.2.1,u.1*u.2.2.2),u.1)

theorem scale_iff {x y z : ℕ} (hm : 0 < m) :
    (m*x,m*y,m*z) ∈ solutions 1 n ↔ (x,y,z) ∈ solutions m n := by
  have e : 1*(m*x)*(m*y)*(m*z) = m^2*(m*x*y*z) := by ring
  have f : n*(m*y*(m*z)+m*x*(m*z)+m*x*(m*y)) = m^2*(n*(y*z+x*z+x*y)) := by ring
  have h : 0 < m^2 := by positivity
  simp only [solutions,Set.mem_ofPred_eq,e,f,Nat.mul_pos_iff_of_pos_left hm,
    Nat.mul_le_mul_left_iff hm,Nat.mul_right_inj h.ne']

theorem scale_bijective (n : ℕ) : Set.BijOn scale (allSolutions n) (marked n) := by
  constructor
  · rintro ⟨m,x,y,z⟩ ⟨hm,h⟩
    exact ⟨(scale_iff hm).mpr h,Nat.dvd_gcd (dvd_mul_right _ _)
      (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))⟩
  constructor
  · rintro ⟨m,x,y,z⟩ ⟨hm,_⟩ ⟨a,b,c,d⟩ _ e
    simp only [scale,Prod.mk.injEq] at e
    change 0 < m at hm
    obtain ⟨⟨x',y',z'⟩,rfl⟩ := e
    rw [Nat.eq_of_mul_eq_mul_left hm x',Nat.eq_of_mul_eq_mul_left hm y',
        Nat.eq_of_mul_eq_mul_left hm z']
  · rintro ⟨⟨X,Y,Z⟩,m⟩ ⟨h,dv⟩
    change (X,Y,Z) ∈ solutions 1 n at h
    change m ∣ X.gcd (Y.gcd Z) at dv
    obtain ⟨x,rfl⟩ := dvd_trans dv (Nat.gcd_dvd_left _ _)
    have d := dvd_trans dv (Nat.gcd_dvd_right _ _)
    obtain ⟨y,rfl⟩ := dvd_trans d (Nat.gcd_dvd_left _ _)
    obtain ⟨z,rfl⟩ := dvd_trans d (Nat.gcd_dvd_right _ _)
    have hm := Nat.pos_of_mul_pos_right (show 0 < m*x from h.1)
    exact ⟨(m,x,y,z),⟨hm,(scale_iff hm).mp h⟩,rfl⟩

theorem allCount_marked (n : ℕ) : allCount n = (marked n).ncard :=
  (scale_bijective n).ncard_eq

theorem allCount_le (hn : 0 < n) :
    (allSolutions n).Finite ∧ allCount n ≤ count 1 n * envelope (height n) := by
  let f := fun u : Triple × ℕ => (u.1,rank u.1.1 u.2)
  let goal := solutions 1 n ×ˢ (↑(Finset.range (envelope (height n))) : Set ℕ)
  have fin : goal.Finite := (finite_solutions (by decide) hn).prod (Finset.finite_toSet _)
  have maps : Set.MapsTo f (marked n) goal := by
    intro u hu
    have h := (first_bounds hn hu.1).2
    rw [one_mul] at h
    exact ⟨hu.1,Finset.mem_range.mpr (rank_lt (dvd_trans hu.2 (Nat.gcd_dvd_left _ _)) hu.1.1
      (h.trans ((three_le_eighteen n).trans (height_mono n))))⟩
  have inj : Set.InjOn f (marked n) := by
    rintro ⟨t,d⟩ hd ⟨u,e⟩ he eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨rfl,h⟩ := eq
    have dv : d = e := rank_inj (dvd_trans hd.2 (Nat.gcd_dvd_left _ _))
      (dvd_trans he.2 (Nat.gcd_dvd_left _ _)) hd.1.1 h
    rw [dv]
  have hm := Set.Finite.of_injOn maps inj fin
  refine ⟨Set.Finite.of_injOn (scale_bijective n).mapsTo (scale_bijective n).injOn hm,?_⟩
  rw [allCount_marked]
  refine (Set.ncard_le_ncard_of_injOn f maps inj fin).trans_eq ?_
  simp only [goal,Set.ncard_prod,Set.ncard_coe_finset,Finset.card_range,count]

/-- The same square-root bound holds after summing over all positive
numerators at a fixed (possibly unreduced) target denominator. -/
theorem all_numerators_bound (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → allCount n^(2*k) ≤ C*n^(k+1) := by
  obtain ⟨C,hC⟩ := height_power (Nat.mul_pos (by decide : 0 < 14) hk)
  refine ⟨(172*28^2)^k*C,?_⟩
  intro n hn
  have sq := square_reduced (by decide : 0 < 1) hn (Nat.coprime_one_left n)
  rw [one_mul] at sq
  have b : allCount n^2 ≤ 172*28^2*n*envelope (height n)^14 := by
    calc
      _ ≤ (count 1 n*envelope (height n))^2 := Nat.pow_le_pow_left (allCount_le hn).2 _
      _ = count 1 n^2*envelope (height n)^2 := mul_pow _ _ _
      _ ≤ 172*28^2*n*envelope (height n)^12*envelope (height n)^2 :=
        Nat.mul_le_mul_right _ sq
      _ = _ := by ring
  rw [pow_mul]
  calc
    _ ≤ (172*28^2*n*envelope (height n)^14)^k := Nat.pow_le_pow_left b _
    _ = (172*28^2)^k*n^k*(envelope (height n)^(14*k)) := by rw [pow_mul]; ring
    _ ≤ (172*28^2)^k*n^k*(C*n) := Nat.mul_le_mul_left _ (hC n)
    _ = _ := by ring

end ErdosStraus.Pointwise
