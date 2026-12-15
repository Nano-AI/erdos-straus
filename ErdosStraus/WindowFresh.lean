module

public import ErdosStraus.WindowRows
public import ErdosStraus.Adjacent

/-! Translate rigidity of a projected congruence into statements about
the original two searches. Only older moduli involving r are excluded. -/
public section
namespace ErdosStraus.Window

variable {p r a b w u s : ℕ}

/-- Every earlier test that reads the chosen prime coordinate fails.
Tests using only other coordinates may have succeeded. -/
@[expose] def Fresh (p r s : ℕ) : Prop :=
  ∀ t, 0 < t → t < s →
    (r ∣ 4*t → ¬ ProductStep p t) ∧ (r ∣ 4*t-1 → ¬ SplitHit p t)

private theorem projects {A C x : ℕ} (pin : r ∣ p*C+A) (dv : r ∣ p+x) :
    C*x ≡ A [MOD r] := by
  have step : r ∣ p*C+C*x := by
    rw [mul_comm p,← mul_add]
    exact Nat.dvd_mul_left_of_dvd dv _
  exact Nat.ModEq.add_left_cancel' (p*C) (step.modEq_zero_nat.trans pin.zero_modEq_nat)

private theorem extract {t : ℕ} (pr : Nat.Prime r) (gt : 2 < r) (dv : r ∣ 4*t) :
    r ∣ t := by
  refine (pr.dvd_mul.mp dv).resolve_left ?_
  intro bad
  have two := (pr.dvd_mul.mp (show r ∣ 2*2 from bad)).elim id id
  exact gt.not_ge (Nat.le_of_dvd (by decide : 0 < 2) two)

theorem Direct.fresh (h : Direct r a b w) (pin : r ∣ p+w) :
    Fresh p r (r*(a*b)) := by
  have gt : 2 < r := by have := h.ratio.num; have := h.shift_small; omega
  have pin' : r ∣ p*1+w := by rwa [mul_one]
  intro t ht lt
  constructor
  · rintro dr ⟨D,d,z,⟨v,hv⟩,hit⟩
    have res := projects pin' (dvd_trans dr hit)
    rw [one_mul] at res
    obtain ⟨c,rfl⟩ := extract h.prime gt dr
    exact h.excludes_product (Nat.pos_of_mul_pos_left ht)
      (Nat.lt_of_mul_lt_mul_left lt) d hv.symm res
  · rintro dr ⟨e,f,prod,hit⟩
    have res := projects pin' (dvd_trans dr hit)
    rw [one_mul] at res
    obtain ⟨c,hc⟩ := dr
    have cp : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < r*c)
    have less : c < 4*(a*b) := Nat.lt_of_mul_lt_mul_left
      (show r*c < r*(4*(a*b)) by rw [show r*(4*(a*b)) = 4*(r*(a*b)) by ring]; omega)
    exact h.excludes_split cp less (by omega) prod res

theorem Direct.hit (h : Direct r a b w) (small : 4*(a*b) ∣ p+w) (pin : r ∣ p+w) :
    ProductStep p (r*(a*b)) := by
  have ha := h.pos
  have hb := h.pos'
  have lt := h.size.1.trans_lt (h.size.2.trans h.shift_small)
  have co := h.prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by positivity) lt)
  refine ⟨a,by exact Nat.dvd_mul_left_of_dvd (dvd_mul_right _ _) _,w,?_,?_⟩
  · rw [show 4*(r*(a*b))*a = 4*r*(a^2*b) by ring]
    exact h.divides
  rw [show 4*(r*(a*b)) = r*(4*(a*b)) by ring]
  exact co.mul_dvd_of_dvd_of_dvd pin small

theorem Split.fresh (h : Split r u a b) (eq : 4*s = r*u+1) (pin : r ∣ p*b+a) :
    Fresh p r s := by
  intro t ht lt
  have hu : 0 < u := Nat.pos_of_mul_pos_left (by omega : 0 < r*u)
  have gt : 2 < r := by
    have sizes := h.gap.bounds h.ratio hu
    have := h.num
    omega
  constructor
  · rintro dr ⟨D,d,z,⟨v,hv⟩,hit⟩
    have res := projects pin (dvd_trans dr hit)
    obtain ⟨c,rfl⟩ := extract h.prime gt dr
    have le : c ≤ u := Nat.le_of_mul_le_mul_left (by omega : r*c ≤ r*u) h.prime.pos
    exact h.excludes_product (Nat.pos_of_mul_pos_left ht) le d hv.symm res
  · rintro dr ⟨e,f,prod,hit⟩
    have res := projects pin (dvd_trans dr hit)
    rw [show b*(4*e) = 4*b*e by ring] at res
    obtain ⟨c,hc⟩ := dr
    have cp : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < r*c)
    have less : c < u := Nat.lt_of_mul_lt_mul_left (show r*c < r*u by omega)
    exact h.excludes_split cp less (by omega) prod res

theorem Split.hit (h : Split r u a b) (eq : 4*s = r*u+1)
    (small : u ∣ p*b+a) (pin : r ∣ p*b+a) : SplitHit p s := by
  have hu : 0 < u := Nat.pos_of_mul_pos_left (by omega : 0 < r*u)
  have ha := h.num
  have hb := h.den
  have lt : u < r := by
    have bound := (h.gap.bounds h.ratio hu).1
    exact lt_of_le_of_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) u).trans
      (Nat.le_mul_of_pos_left _ (by positivity))) bound
  have co := h.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu lt)
  have condition := co.mul_dvd_of_dvd_of_dvd pin small
  have dv : a*b ∣ s := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
    (by rw [eq]; exact h.divides)
  obtain ⟨k,rfl⟩ := dv
  refine ⟨a^2*k,b^2*k,by ring,?_⟩
  rw [show 4*(a*b*k) - 1 = r*u by omega]
  have cb : (r*u).Coprime b := by
    apply Nat.coprime_of_dvd
    intro q pr dq db
    have dv' : q ∣ 4*(a*b*k) := Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd db a) k) 4
    rw [eq] at dv'
    exact pr.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right dq).mpr dv'))
  apply cb.dvd_of_dvd_mul_left
  have val : b*(p + 4*(a^2*k)) = p*b+a+r*u*a := by
    calc
      _ = p*b+(4*(a*b*k))*a := by ring
      _ = _ := by rw [eq]; ring
  rw [val]
  exact dvd_add condition (dvd_mul_right _ _)

end ErdosStraus.Window
