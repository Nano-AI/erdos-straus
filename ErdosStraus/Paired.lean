module

public import ErdosStraus.SplitClasses

/-! Two types from one divisor. A Type II certificate 4acd−1 | pc+a
also gives a Type I certificate when 4ac divides p−1. -/
public section
namespace ErdosStraus

/-- The two triples differ in how many denominators are multiples of p.
For the first triple, swap the last two entries if b < a. -/
theorem paired_formulas {p a c d b k R : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (small : R < p) (modulus : 4*(a*c*d) = R+1)
    (factor : p*c+a = R*b) (cong : p = 4*(a*c*k)+1) :
    let e := d+k
    let x := a*b*d
    let y := p*(a*c*d)
    let z := p*(b*c*d)
    let X := a*c*e
    let Y := a*b*e
    let Z := p*(b*c*e)
    (0 < x ∧ x < p ∧ p ≤ y ∧ p ≤ z ∧ y ≠ z ∧ p ∣ y ∧ p ∣ z ∧
      4*x*y*z = p*(y*z+x*z+x*y)) ∧
    (0 < X ∧ X < Y ∧ Y < Z ∧ ¬p ∣ X ∧ ¬p ∣ Y ∧ p ∣ Z ∧
      4*X*Y*Z = p*(Y*Z+X*Z+X*Y)) := by
  let e := d+k
  have pp := hp.pos
  have hb := Nat.pos_of_mul_pos_left (show 0 < R*b by rw [← factor]; positivity)
  have bs : c < b := by
    by_contra! le
    have h := Nat.mul_le_mul_left R le
    have := Nat.mul_lt_mul_of_pos_right small hc
    omega
  have lb : a ≤ a*c*d := (Nat.le_mul_of_pos_right _ hc).trans (Nat.le_mul_of_pos_right _ hd)
  have ap : a < p := by omega
  have na := Nat.not_dvd_of_pos_of_lt ha ap
  have ab : a ≠ b := by
    rintro rfl
    have h : R*a = (R-1)*a+a := by rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
    have dv : p ∣ (R-1)*a := by rw [show (R-1)*a = p*c by omega]; exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp dv).elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) na
  have key : 4*(a*c*d)*b = p*c+a+b := by rw [modulus,add_one_mul,factor]
  have key' : 4*(a*c*e) = p+R := by unfold e; rw [mul_add,mul_add,modulus,cong]; omega
  have nd : ¬p ∣ a*c*e := by
    intro div
    have h := Nat.dvd_mul_left_of_dvd div 4
    rw [key'] at h
    exact Nat.not_dvd_of_pos_of_lt (by omega) small ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h)
  have nb : ¬p ∣ b := by
    intro div
    have h := Nat.dvd_mul_left_of_dvd div R
    rw [← factor] at h
    exact na ((Nat.dvd_add_iff_right (dvd_mul_right p c)).mpr h)
  have ne : ¬p ∣ a*b*e := by
    intro h
    rcases hp.dvd_mul.mp h with f | g
    · exact (hp.dvd_mul.mp f).elim na nb
    · exact nd (Nat.dvd_mul_left_of_dvd g _)
  have pc : a < p*c := ap.trans_le (Nat.le_mul_of_pos_right _ hc)
  have bc : b < p*c := by
    have h := Nat.mul_le_mul_right b (show 2 ≤ R by omega)
    omega
  have xp : a*b*d < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*c)
    rw [show 4*c*(a*b*d) = 4*(a*c*d)*b by ring,key,
      show 4*c*p = 4*(p*c) by ring]
    omega
  have ep : 0 < e := by unfold e; omega
  refine ⟨⟨by positivity,xp,Nat.le_mul_of_pos_right _ (by positivity),
    Nat.le_mul_of_pos_right _ (by positivity),?_,dvd_mul_right _ _,dvd_mul_right _ _,?_⟩,
    ⟨by positivity,Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left bs ha) ep,
      ?_,nd,ne,dvd_mul_right _ _,?_⟩⟩
  · intro h
    exact ab (Nat.eq_of_mul_eq_mul_right hc
      (Nat.eq_of_mul_eq_mul_right hd (Nat.eq_of_mul_eq_mul_left pp h)))
  · calc
      _ = (p^2*a*b*c*d^2)*(4*(a*c*d)*b) := by ring
      _ = _ := by rw [key]; ring
  · rw [show p*(b*c*(d+k)) = p*c*b*(d+k) by ring]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right pc hb) ep
  · have bal : 4*(a*c*e)*b = p*(b+c)+a := by
      rw [key',add_mul,← factor]; ring
    change 4*(a*c*e)*(a*b*e)*(p*(b*c*e)) =
      p*(a*b*e*(p*(b*c*e)) + a*c*e*(p*(b*c*e)) + a*c*e*(a*b*e))
    calc
      _ = (p*a*b*c*e^2)*(4*(a*c*e)*b) := by ring
      _ = _ := by rw [bal]; ring

/-- A Type II index t paired with a Type I solution whose first
denominator is (p+4t−1)/4. Different indices give different first terms. -/
@[expose] def PairedAt (p t : ℕ) : Prop :=
  SplitHit p t ∧ ∃ X Y Z : ℕ, 4*X+1 = p+4*t ∧ 0 < X ∧ X < Y ∧ Y < Z ∧
    ¬p ∣ X ∧ ¬p ∣ Y ∧ p ∣ Z ∧ 4*X*Y*Z = p*(Y*Z+X*Z+X*Y)

/-- A single factor test yields both types even when a,c are not coprime. -/
theorem paired_of_factor {p a c t : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : 0 < c)
    (ht : 0 < t) (lt : 4*t-1 < p) (div : a*c ∣ t) (cong : 4*(a*c) ∣ p-1)
    (test : 4*t-1 ∣ p*c+a) : PairedAt p t := by
  have hit : SplitHit p t := (split_iff_witness ht).mpr
    ⟨by omega,a,c,ha,hc,by rwa [show (4*t-1+1)/4 = t by omega],test⟩
  obtain ⟨d,ed⟩ := div
  obtain ⟨k,ek⟩ := cong
  obtain ⟨b,eb⟩ := test
  have hd := Nat.pos_of_mul_pos_left (show 0 < a*c*d by omega)
  have pc : p = 4*(a*c*k)+1 := by rw [← mul_assoc]; omega
  have pair := paired_formulas hp ha hc hd lt (by omega) eb pc
  refine ⟨hit,a*c*(d+k),a*b*(d+k),p*(b*c*(d+k)),?_,pair.2⟩
  rw [mul_add,mul_add,← ed]; omega

/-- Every successful split whose index divides (p−1)/4 has a companion. -/
theorem paired_of_split {p t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (div : 4*t ∣ p-1) (hit : SplitHit p t) : PairedAt p t := by
  have le := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) div
  obtain ⟨_,a,c,ha,hc,dv,test⟩ := (split_iff_witness ht).mp hit
  rw [show (4*t-1+1)/4 = t by omega] at dv
  exact paired_of_factor hp ha hc ht (by omega) dv
    (dvd_trans (Nat.mul_dvd_mul_left 4 dv) div) test

end ErdosStraus
