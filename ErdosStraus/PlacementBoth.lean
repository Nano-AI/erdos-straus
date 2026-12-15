module

public import ErdosStraus.PlacementVieta

/-!
Allow the two placements to have *different* distinguished parameters.
They are forced to agree. For p congruent to one modulo four the resulting
pair criterion reduces to a divisor of p+1 congruent to three modulo four.
-/
public section
namespace ErdosStraus.Placement
variable {m p a a' b c h k L : ℕ}

@[expose] def Criterion (p m : ℕ) : Prop :=
  m ∣ p+1 ∨ p ≡ 1 [MOD m] ∧ ∃ d : ℕ, d ∣ p+1 ∧ m ∣ d+1

private theorem of_plus (mx : m ∣ L) (hl : 2 ≤ L) (pos : 0 < h)
    (ge : 1 < h) (eq : h*h = 1+L*b*c) (neg : L ∣ h+1)
    (hit : m*(b*c) ∣ p+h) : p ≡ 1 [MOD m] ∧ ∃ d : ℕ, d ∣ p+1 ∧ m ∣ d+1 := by
  have hp := dvd_trans (dvd_mul_right _ _) hit
  have d1 := dvd_trans mx neg
  have md : p ≡ 1 [MOD m] := by
    rw [add_comm] at d1
    exact Nat.ModEq.add_right_cancel' h (hp.modEq_zero_nat.trans d1.modEq_zero_nat.symm)
  obtain ⟨r,hr⟩ := neg
  have bc : b*c = (h-1)*r := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < L by omega)
    calc
      L*(b*c) = h*h-1 := by rw [← mul_assoc]; omega
      _ = (h-1)*(h+1) := by
        obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ h from pos)
        rw [hu,add_tsub_cancel_left]
        apply Nat.sub_eq_of_eq_add
        ring
      _ = _ := by rw [hr]; ring
  obtain ⟨g,hg⟩ := hit
  rw [bc,show m*((h-1)*r)*g = (h-1)*(m*r*g) by ring,show p+h = p+1+(h-1) by omega] at hg
  have dv : h-1 ∣ p+1 := (Nat.dvd_add_iff_left (dvd_refl _)).mpr ⟨_,hg⟩
  obtain ⟨d,ed⟩ := dv
  refine ⟨md,d,⟨h-1,ed.trans (mul_comm _ _)⟩,?_⟩
  have md' : d+1 = m*r*g := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < h-1 by omega)
    rw [mul_add,mul_one,← ed,hg]
  rw [md']
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- Both placements with the same b,c necessarily have the same h.
The input divisors h and k need not be assumed equal. -/
theorem simultaneous (hm : 2 ≤ m) (hb : 0 < b) (hc : 0 < c)
    (dh : h ∣ b+c) (dk : k ∣ b+c)
    (two : m*(b*c) ∣ p+h) (one : m*(b*c) ∣ 1+p*k) : h = k ∧ Criterion p m := by
  have ph := Nat.pos_of_dvd_of_pos dh (add_pos hb hc)
  have pk := Nat.pos_of_dvd_of_pos dk (add_pos hb hc)
  have mp := dvd_trans (dvd_mul_right _ _) two
  by_cases small : h*k = 1
  · obtain ⟨rfl,rfl⟩ : h = 1 ∧ k = 1 := by simpa using small
    exact ⟨rfl,Or.inl mp⟩
  have gt : 1 < h*k := by have := Nat.mul_pos ph pk; omega
  have e : (p+h)*k = 1+p*k+(h*k-1) := by rw [add_mul]; omega
  have dv : m*(b*c) ∣ h*k-1 :=
    (Nat.dvd_add_iff_right one).mpr (e ▸ dvd_mul_of_dvd_left two k)
  obtain ⟨j,hj⟩ := dv
  have pj := Nat.pos_of_mul_pos_left (show 0 < m*(b*c)*j by rw [← hj]; omega)
  let L := m*j
  have big : 2 ≤ L := hm.trans (Nat.le_mul_of_pos_right m pj)
  have rel : h*k = 1+L*b*c := by
    have eq : L*b*c = m*(b*c)*j := by unfold L; ring
    rw [eq,← hj]; omega
  obtain ⟨same,sign⟩ := joint_divisors big rel dh dk
  subst k
  refine ⟨rfl,?_⟩
  rcases sign with plus | minus
  · have r := ((plus.of_dvd (show m ∣ L from dvd_mul_right _ _)).add_left p).dvd_iff (dvd_refl _)
    exact Or.inl (r.mp mp)
  have ge : 1 < h := by
    by_contra! bad
    have : h = 1 := by omega
    simp [this] at small
  exact Or.inr (of_plus (dvd_mul_right _ _) big ph ge rel minus two)

theorem shared_parameters (hm : 2 ≤ m) (s : Shape a b c) (s' : Shape a' b c)
    (two : Hit m p 1 a b c) (one : Hit m 1 p a' b c) : a = a' ∧ Criterion p m := by
  obtain ⟨h,eh⟩ := s.div
  obtain ⟨k,ek⟩ := s'.div
  rw [hit_iff s.pa eh,one_mul] at two
  rw [hit_iff s'.pa ek] at one
  obtain ⟨same,hit⟩ := simultaneous hm s.pb s.pc ⟨a,by rw [eh,mul_comm]⟩
    ⟨a',by rw [ek,mul_comm]⟩ two one
  subst k
  exact ⟨Nat.eq_of_mul_eq_mul_right (s.small eh).1 (eh.symm.trans ek),hit⟩

theorem complementary_iff (hm : 2 ≤ m) :
    (∃ a a' b c, Shape a b c ∧ Shape a' b c ∧ Hit m p 1 a b c ∧ Hit m 1 p a' b c) ↔
    Criterion p m := by
  constructor
  · rintro ⟨a,a',b,c,s,s',two,one⟩
    exact (shared_parameters hm s s' two one).2
  rintro (hd | ⟨rem,d,⟨c,dc⟩,md⟩)
  · have s : Shape 2 1 1 := ⟨by decide,by decide,by decide,by decide,by decide⟩
    have eq : 1+1 = 2*1 := by decide
    exact ⟨2,2,1,1,s,s,(hit_iff s.pa eq).mpr (by simpa using hd),
      (hit_iff s.pa eq).mpr (by simpa [add_comm] using hd)⟩
  have hc := Nat.pos_of_mul_pos_left (show 0 < d*c by rw [← dc]; omega)
  have s : Shape 1 1 c := ⟨by decide,by decide,hc,Nat.coprime_one_left _,one_dvd _⟩
  have eq : 1+c = 1*(1+c) := by rw [one_mul]
  have dp := ((rem.add_left d).dvd_iff (dvd_refl _)).mpr md
  refine ⟨1,1,1,c,s,s,(hit_iff s.pa eq).mpr ?_,(hit_iff s.pa eq).mpr ?_⟩
  · rw [one_mul,one_mul,← add_assoc,dc]
    simpa only [add_mul,one_mul] using mul_dvd_mul md (dvd_refl c)
  · rw [one_mul,mul_add,mul_one,← add_assoc,add_comm 1,dc]
    simpa only [add_mul] using mul_dvd_mul dp (dvd_refl c)

end ErdosStraus.Placement
