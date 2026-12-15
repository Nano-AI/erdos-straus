module

public import ErdosStraus.Opposite
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic

/-! The product test in `slice_iff_two_tests` uses d = u*v dividing x²
with 4*d+1 divisible by the shift q = 4*x-p. For fixed p ≡ 1 mod 4,
each d can pass at only one first denominator. -/
public section
namespace ErdosStraus

/-- An elementary descent. The step sends (a,H) to (a−ne,e) where
e = H−cwa. It preserves the coefficient w and the residue of a modulo n. -/
theorem shift_descent {n c w a H : ℕ} (hn : 1 < n) (hc : 0 < c) (hw : 0 < w)
    (ha : 0 < a) (hH : 0 < H) (eq : c*w*a*(a+n*H) = n*H^2+c) :
    w = 1 ∧ a % n = 1 := by
  induction a using Nat.strong_induction_on generalizing H with
  | ind a ih =>
    by_cases one : w*a*a = 1
    · have a1 := Nat.eq_one_of_mul_eq_one_left one
      rw [a1,mul_one,mul_one] at one
      exact ⟨one,by rw [a1,Nat.mod_eq_of_lt hn]⟩
    have big : c < c*w*a*a := by
      have pos : 0 < w*a*a := by positivity
      rw [mul_assoc (c*w),mul_assoc c,← mul_assoc w]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < w*a*a by omega) hc
    have lt : c*w*a < H := by
      apply Nat.lt_of_mul_lt_mul_left (a := n*H)
      rw [mul_add] at eq
      rw [mul_comm (n*H) (c*w*a), show n*H*H = n*H^2 by ring]
      omega
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le lt.le
    have ep : 0 < e := by omega
    have key : c*w*a*a = n*H*e+c := by
      apply Nat.add_left_cancel (n := n*H*(c*w*a))
      calc
        _ = c*w*a*(a+n*H) := by ring
        _ = _ := by rw [eq,he]; ring
    have small : n*e < a := by
      apply Nat.lt_of_mul_lt_mul_left (a := c*w*a)
      rw [key,he,show n*(c*w*a+e)*e = c*w*a*(n*e)+n*e^2 by ring]
      omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le' small.le
    have step : c*w*b*(b+n*e) = n*e^2+c := by
      apply Nat.add_left_cancel (n := n*(c*w*a)*e)
      calc
        _ = c*w*a*a := by rw [hb]; ring
        _ = _ := by rw [key,he]; ring
    have ne : 0 < n*e := by positivity
    obtain ⟨w1,modN⟩ := ih b (by omega) (by omega) ep step
    exact ⟨w1,by rw [hb,Nat.add_mul_mod_self_left,modN]⟩

/-- Two distinct divisors of nd+1, separated by nt with d dividing
t², must be complementary and both congruent to 1 modulo n. -/
theorem shift_divisor_collision {n d q v t : ℕ} (hn : 1 < n) (ht : 0 < t) (dt : d ∣ t^2)
    (dq : q ∣ n*d+1) (dv : v ∣ n*d+1) (gap : v = q+n*t) :
    q*v = n*d+1 ∧ q%n = 1 ∧ v%n = 1 := by
  let g := Nat.gcd q v
  let a := q/g
  let b := v/g
  have qp := Nat.pos_of_dvd_of_pos dq (by omega)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ qp
  have gq : g ∣ q := Nat.gcd_dvd_left _ _
  have gv : g ∣ v := Nat.gcd_dvd_right _ _
  have qa : g*a = q := Nat.mul_div_cancel' gq
  have vb : g*b = v := Nat.mul_div_cancel' gv
  have ap : 0 < a := Nat.pos_of_mul_pos_left (qa.symm ▸ qp : 0 < g*a)
  have gd : g.Coprime (n*d) :=
    (Nat.Coprime.coprime_dvd_right (dvd_trans gq dq)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))).symm
  obtain ⟨gn,cd⟩ := Nat.coprime_mul_iff_right.mp gd
  obtain ⟨H,th⟩ := gn.dvd_of_dvd_mul_left
    (show g ∣ n*t by exact (Nat.dvd_add_iff_right gq).mpr (gap ▸ gv))
  have hH : 0 < H := Nat.pos_of_mul_pos_left (th ▸ ht : 0 < g*H)
  have bh : b = a+n*H := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [vb,gap,th,← qa]
    ring
  obtain ⟨c,hc⟩ := (cd.symm.pow_right 2).dvd_of_dvd_mul_left
    (show d ∣ g^2*H^2 by rw [← mul_pow,← th]; exact dt)
  have cp : 0 < c := Nat.pos_of_mul_pos_left
    (show 0 < d*c by rw [← hc]; positivity)
  have ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd gp
  obtain ⟨u,hu⟩ := dvd_trans gq dq
  have au : a ∣ u := Nat.dvd_of_mul_dvd_mul_left gp (by rw [qa,← hu]; exact dq)
  have bu : b ∣ u := Nat.dvd_of_mul_dvd_mul_left gp (by rw [vb,← hu]; exact dv)
  obtain ⟨l,hl⟩ := ab.mul_dvd_of_dvd_of_dvd au bu
  have prod : g*l*a*b = n*d+1 := by rw [hu,hl]; ring
  have wp : 0 < g*l := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (show 0 < g*l*a*b by rw [prod]; omega))
  have eq : c*(g*l)*a*(a+n*H) = n*H^2+c := by
    calc
      _ = c*(g*l*a*b) := by rw [bh]; ring
      _ = _ := by rw [prod,hc]; ring
  obtain ⟨one,am⟩ := shift_descent hn cp wp ap hH eq
  have g1 : g = 1 := Nat.eq_one_of_mul_eq_one_right one
  have aq : a = q := by simpa only [g1,one_mul] using qa
  have bv : b = v := by simpa only [g1,one_mul] using vb
  rw [one,one_mul,aq,bv] at prod
  rw [aq] at am
  exact ⟨prod,am,by rw [gap,Nat.add_mul_mod_self_left,am]⟩

/-- Outside 1 modulo n, a divisor of nd+1 is determined by its residue
modulo ns whenever d divides s². -/
theorem shift_residue_inj {n d s q v : ℕ} (hn : 1 < n) (ds : d ∣ s^2)
    (dq : q ∣ n*d+1) (dv : v ∣ n*d+1) (bad : q%n ≠ 1)
    (eq : q % (n*s) = v % (n*s)) : q = v := by
  have ordered {a b : ℕ} (ab : a < b) (da : a ∣ n*d+1) (db : b ∣ n*d+1)
      (same : a ≡ b [MOD n*s]) : a%n = 1 ∧ b%n = 1 := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ab.le).mp same
    rw [mul_assoc] at hk
    have tp : 0 < s*k := Nat.pos_of_mul_pos_left (show 0 < n*(s*k) by omega)
    have dt : d ∣ (s*k)^2 := by rw [mul_pow]; exact Nat.dvd_mul_right_of_dvd ds _
    exact (shift_divisor_collision hn tp dt da db (by omega)).2
  rcases lt_trichotomy q v with lt | same | gt
  · exact (bad (ordered lt dq dv eq).1).elim
  · exact same
  · exact (bad (ordered gt dv dq eq.symm).2).elim

/-- Counting the distinct Type I residues at fixed d requires no
correction for repeated classes among the divisors of 4d+1. -/
theorem typeI_residue_card {d s : ℕ} (ds : d ∣ s^2) :
    (((4*d+1).divisors.filter (fun q => q%4 = 3)).image (fun q => q % (4*s))).card =
      ((4*d+1).divisors.filter (fun q => q%4 = 3)).card := by
  apply Finset.card_image_of_injOn
  intro q hq v hv eq
  obtain ⟨dq,mod4⟩ := Finset.mem_filter.mp hq
  exact shift_residue_inj (by decide : 1 < 4) ds (Nat.mem_divisors.mp dq).1
    (Nat.mem_divisors.mp (Finset.mem_filter.mp hv).1).1 (by omega) eq

private theorem typeI_shift_le {p x y q v d : ℕ} (hp : p%4 = 1)
    (hx : 4*x = p+q) (hy : 4*y = p+v)
    (dx : d ∣ x^2) (dy : d ∣ y^2) (dq : q ∣ 4*d+1) (dv : v ∣ 4*d+1) :
    y ≤ x := by
  by_contra! lt
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le lt.le
  have mix : d ∣ x*y := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [mul_pow,pow_two d]
    exact Nat.mul_dvd_mul dx dy
  have dt : d ∣ t^2 := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd mix 2)).mpr
    rw [show t^2+2*(x*y) = x^2+y^2 by rw [ht]; ring]
    exact dvd_add dx dy
  obtain ⟨_,mod4,_⟩ := shift_divisor_collision (by decide : 1 < 4) (by omega) dt dq dv (by omega)
  omega

/-- For fixed p ≡ 1 mod 4, the Type I product d determines its shift
and first denominator, even when 4d+1 has many divisors. -/
theorem typeI_shift_unique {p x y q v d : ℕ} (hp : p%4 = 1)
    (hx : 4*x = p+q) (hy : 4*y = p+v)
    (dx : d ∣ x^2) (dy : d ∣ y^2) (dq : q ∣ 4*d+1) (dv : v ∣ 4*d+1) :
    q = v ∧ x = y := by
  have le := typeI_shift_le hp hx hy dx dy dq dv
  have ge := typeI_shift_le hp hy hx dy dx dv dq
  omega

/-- Exchanging the two factors q and v of 4d+1 cannot produce a
different first shift while retaining d. -/
theorem typeI_no_swap {p x y q v d : ℕ} (hp : p%4 = 1)
    (hx : 4*x = p+q) (hy : 4*y = p+v)
    (dx : d ∣ x^2) (dy : d ∣ y^2) (prod : q*v = 4*d+1) :
    q = v ∧ x = y :=
  typeI_shift_unique hp hx hy dx dy ⟨v,prod.symm⟩ ⟨q,by rw [mul_comm v,prod]⟩

end ErdosStraus
