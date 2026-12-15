module

public import ErdosStraus.Gap

/-! For the complementary case z=p*Z with p not dividing x or y,
the shift v=(4*Z-1)/p replaces the shift a=4*x-p. -/
public section
namespace ErdosStraus

private theorem cancel_last {p x y Z : ℕ} (hp : 0 < p) :
    4*x*y*(p*Z) = p*(y*(p*Z)+x*(p*Z)+x*y) ↔
    4*Z*(x*y) = p*Z*(x+y)+x*y := by
  have h1 : 4*x*y*(p*Z) = p*(4*Z*(x*y)) := by ring
  have h2 : y*(p*Z)+x*(p*Z)+x*y = p*Z*(x+y)+x*y := by ring
  rw [h1,h2]
  exact ⟨Nat.eq_of_mul_eq_mul_left hp,congrArg (p * ·)⟩

/-- Every solution with just z divisible by p has this form. -/
theorem largest_shift {p x y Z : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (hz : 0 < Z) (eq : 4*x*y*(p*Z) = p*(y*(p*Z)+x*(p*Z)+x*y)) :
    ∃ v : ℕ, 0 < v ∧ 4*Z = p*v+1 ∧ v*x*y = Z*(x+y) := by
  have e := (cancel_last hp.pos).mp eq
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 4*Z by omega)
  have e' : c*(x*y) = p*(Z*(x+y)) := by
    rw [hc, add_mul, one_mul, add_comm (x*y), mul_assoc p] at e
    exact Nat.add_right_cancel e
  have div : p ∣ c*(x*y) := ⟨Z*(x+y),e'⟩
  have dc := (hp.dvd_mul.mp div).resolve_right (fun h => (hp.dvd_mul.mp h).elim hx hy)
  obtain ⟨v,hv⟩ := dc
  rw [hv,mul_assoc] at e'
  exact ⟨v,Nat.pos_of_ne_zero (fun h => by simp [h] at hv; omega),by omega,
         by rw [mul_assoc]; exact Nat.eq_of_mul_eq_mul_left hp.pos e'⟩

private theorem last_curve {p x y Z v : ℕ} (hp : 0 < p) (hs : 4*Z = p*v+1) :
    4*x*y*(p*Z) = p*(y*(p*Z)+x*(p*Z)+x*y) ↔ v*x*y = Z*(x+y) := by
  rw [cancel_last hp,hs,add_mul,one_mul,← mul_assoc (p*v),mul_assoc p v x,
      mul_assoc p (v*x),mul_assoc p Z]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h),
    fun h => by rw [h]⟩

/-- For a fixed largest denominator, just one divisor of Z² with the
right remainder is necessary and sufficient. -/
theorem last_iff_divisor {p Z v : ℕ} (hp : 0 < p) (hv : 0 < v) (hs : 4*Z = p*v+1) :
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ y < p*Z ∧
        4*x*y*(p*Z) = p*(y*(p*Z)+x*(p*Z)+x*y)) ↔
    ∃ d : ℕ, 0 < d ∧ d < Z ∧ d ∣ Z^2 ∧ v ∣ Z+d := by
  have hZ : 0 < Z := by omega
  constructor
  · rintro ⟨x,y,hx,hxy,_,eq⟩
    have h := (last_curve hp hs).mp eq
    have lo : Z < v*x := Nat.lt_of_mul_lt_mul_right (a := y) (by
      rw [h]; exact Nat.mul_lt_mul_of_pos_left (by omega) hZ)
    have hi : v*x < 2*Z := Nat.lt_of_mul_lt_mul_right (a := y) (by
      rw [h, show 2*Z*y = Z*(y+y) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hZ)
    have lt := Nat.mul_lt_mul_of_pos_left hxy hv
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lo.le
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (lo.trans lt).le
    refine ⟨d,by omega,by omega,⟨e,?_⟩,⟨x,hd.symm⟩⟩
    apply Nat.add_left_cancel (n := Z^2+Z*(d+e))
    calc
      _ = Z*(Z+d+(Z+e)) := by ring
      _ = v*(Z*(x+y)) := by rw [← hd,← he]; ring
      _ = (v*x)*(v*y) := by rw [← h]; ring
      _ = _ := by rw [hd,he]; ring
  · rintro ⟨d,hd,lt,dvd,⟨x,hx⟩⟩
    have cop : Nat.Coprime v Z := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have h1 := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left v Z) p
      have h2 := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right v Z) 4
      exact (Nat.dvd_add_iff_right h1).mpr (hs ▸ h2)
    have cd := Nat.Coprime.coprime_dvd_right dvd (cop.pow_right 2)
    obtain ⟨e,he⟩ := dvd
    have de : Z < e := Nat.lt_of_mul_lt_mul_left (a := d) (by
      rw [← he,pow_two]; exact Nat.mul_lt_mul_of_pos_right lt hZ)
    have div : v ∣ Z+e := cd.dvd_of_dvd_mul_left (by
      refine ⟨Z*x,?_⟩
      calc
        _ = Z*(Z+d) := by rw [mul_add, ← he]; ring
        _ = _ := by rw [hx]; ring)
    obtain ⟨y,hy⟩ := div
    have emax : e ≤ Z^2 := Nat.le_of_dvd (by positivity) ⟨d, by rw [he,mul_comm]⟩
    have bound : Z+e < v*(p*Z) := by
      have h : v*(p*Z)+Z = 4*Z^2 := by
        calc
          _ = (p*v+1)*Z := by ring
          _ = _ := by rw [← hs]; ring
      have := Nat.mul_le_mul_left Z (show 1 ≤ Z by omega)
      rw [mul_one, ← pow_two] at this
      omega
    refine ⟨x,y,Nat.pos_of_ne_zero (fun h => by simp [h] at hx; omega),
      Nat.lt_of_mul_lt_mul_left (a := v) (by omega),
      Nat.lt_of_mul_lt_mul_left (a := v) (by omega),(last_curve hp hs).mpr ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hv
    calc
      _ = (v*x)*(v*y) := by ring
      _ = Z*(Z+d+(Z+e)) := by
        rw [← hx,← hy]
        ring_nf
        rw [he]
        ring
      _ = _ := by rw [hx,hy]; ring

end ErdosStraus
