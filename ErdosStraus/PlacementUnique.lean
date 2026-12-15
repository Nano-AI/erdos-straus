module

public import ErdosStraus.PlacementSign
import Mathlib.Tactic.Ring

/-!
Uniqueness of the distinguished parameter for one type, and exact
tests for changing the type by complementing all coefficients or by
changing a single coefficient.
-/
public section
namespace ErdosStraus.Placement
variable {a b c f h k m p A B t : ℕ}

private theorem unit_cancel (w : A = 1 ∨ B = 1)
    (u : t ∣ A+B*h) (v : t ∣ A+B*k) : h ≡ k [MOD t] := by
  rcases w with rfl | rfl
  · have e := (dvd_mul_of_dvd_left v h).modEq_zero_nat.trans
      (dvd_mul_of_dvd_left u k).zero_modEq_nat
    rw [show (1+B*k)*h = h+B*h*k by ring, show (1+B*h)*k = k+B*h*k by ring] at e
    exact Nat.ModEq.add_right_cancel' _ e
  · rw [one_mul] at u v
    exact Nat.ModEq.add_left_cancel' A (u.modEq_zero_nat.trans v.zero_modEq_nat)

theorem same_divisor (w : A = 1 ∨ B = 1) (ph : 0 < h) (pk : 0 < k)
    (sh : h ≤ t) (sk : k ≤ t) (u : t ∣ A+B*h) (v : t ∣ A+B*k) : h = k := by
  have e := ((unit_cancel w u v).sub_right (a := 1) ph pk).eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem same_pair (hm : 2 ≤ m) (w : A = 1 ∨ B = 1) (s : Shape a b c) (s' : Shape f b c)
    (u : Hit m A B a b c) (v : Hit m A B f b c) : a = f := by
  obtain ⟨h,eh⟩ := s.div
  obtain ⟨k,ek⟩ := s'.div
  have ⟨ph,lh⟩ := s.small eh
  have ⟨pk,lk⟩ := s'.small ek
  have le : b*c+1 ≤ m*(b*c) := by
    have x := Nat.mul_pos s.pb s.pc
    have := Nat.mul_le_mul_right (b*c) hm
    omega
  obtain rfl := same_divisor w ph pk (lh.trans le) (lk.trans le)
    ((hit_iff s.pa eh).mp u) ((hit_iff s'.pa ek).mp v)
  exact Nat.eq_of_mul_eq_mul_right ph (eh.symm.trans ek)

private theorem small_swap (hm : 3 ≤ m) (s : Shape a b c) (s' : Shape b a c)
    (eq : b+c = a*h) : h ≤ m*c := by
  have le := Nat.le_of_dvd (add_pos s.pa s.pc) s'.div
  have h₁ : h ≤ 1+2*c := by
    apply Nat.le_of_mul_le_mul_left _ s.pa
    rw [← eq,mul_add,mul_one]
    have := Nat.le_mul_of_pos_left (2*c) s.pa
    omega
  have := Nat.mul_le_mul_right c hm
  have := s.pc
  omega

/-- If two different positions in a given multiset would qualify
for the same type, the values in those positions are equal. -/
theorem same_type (hm : 3 ≤ m) (w : A = 1 ∨ B = 1)
    (s : Shape a b c) (s' : Shape b a c)
    (u : Hit m A B a b c) (v : Hit m A B b a c) : a = b := by
  obtain ⟨h,eh⟩ := s.div
  obtain ⟨k,ek⟩ := s'.div
  rw [hit_iff s.pa eh] at u
  rw [hit_iff s'.pa ek] at v
  have x : m*c ∣ m*(b*c) := Nat.mul_dvd_mul_left m (dvd_mul_left _ _)
  have y : m*c ∣ m*(a*c) := Nat.mul_dvd_mul_left m (dvd_mul_left _ _)
  obtain rfl := same_divisor w (s.small eh).1 (s'.small ek).1
    (small_swap hm s s' eh) (small_swap hm s' s ek) (dvd_trans x u) (dvd_trans y v)
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos h)
  rw [Nat.mul_succ,Nat.mul_succ,← eh,← ek]
  omega

/-- From Type II at a, changing the coefficient of c gives Type I
at b precisely when m*a*b divides p−1. No change of scale is assumed. -/
theorem single_flip (pp : 0 < p) (pc : 0 < c) (hit : Hit m p 1 a b c) :
    Hit m 1 p b a c ↔ m*a*b ∣ p-1 := by
  have e : 1*b+p*(a+c) = p*a+1*(b+c)+(p-1)*c := by
    obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p from pp)
    rw [ex,add_tsub_cancel_left]; ring
  unfold Hit at *
  rw [e,mul_right_comm m b a,← Nat.dvd_add_iff_right hit,Nat.mul_dvd_mul_iff_right pc]

theorem complement (pp : 0 < p) (two : t ∣ p+h) :
    t ∣ 1+p*h ↔ t ∣ p^2-1 := by
  have l : 1 ≤ p^2 := pow_pos pp _
  have e : p*(p+h) = 1+p*h+(p^2-1) := by
    rw [mul_add,← pow_two]; omega
  have a := dvd_mul_of_dvd_right two p
  rw [e] at a
  exact ⟨fun d => (Nat.dvd_add_iff_right d).mpr a,fun d => (Nat.dvd_add_iff_left d).mpr a⟩

/-- Conversely, starting in Type I also gives the same test. -/
theorem complement_rev (pp : 0 < p) (one : t ∣ 1+p*h) :
    t ∣ p+h ↔ t ∣ p^2-1 := by
  refine ⟨fun d => (complement pp d).mp one,fun d => ?_⟩
  have l : 1 ≤ p^2 := pow_pos pp _
  have e : p*(1+p*h) = (p^2-1)*h+(p+h) := by
    have x : (p^2-1+1)*h = p^2*h := by rw [Nat.sub_add_cancel l]
    rw [add_mul,one_mul] at x
    rw [mul_add,mul_one,← mul_assoc,← pow_two]
    omega
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left d h)).mpr
  rw [← e]
  exact dvd_mul_of_dvd_right one _

theorem integral_complement_iff (hm : p%4 = 1) :
    (∃ a b c, Shape a b c ∧
      (Hit 4 p 1 a b c ∧ Hit 1 1 p a b c ∨ Hit 4 1 p a b c ∧ Hit 1 p 1 a b c)) ↔
    ∃ z : ℕ, z ∣ p+1 ∧ z%4 = 3 := by
  constructor
  · rintro ⟨a,b,c,s,x⟩
    have hit : Hit 4 p 1 a b c ∨ Hit 4 1 p a b c := x.imp And.left And.left
    have j := target_sign hm s hit
    obtain ⟨h,eh⟩ := s.div
    have dv : b*c ∣ p^2-1 := by
      have pp : 0 < p := by omega
      simp only [hit_iff s.pa eh,one_mul] at x
      rcases x with ⟨two,one⟩ | ⟨one,two⟩
      · exact (complement pp (dvd_trans (dvd_mul_left _ _) two)).mp one
      · exact (complement pp two).mp (dvd_trans (dvd_mul_left _ _) one)
    exact complementary_factor hm (Nat.mul_pos s.pb s.pc) j fun _ _ _ d => dvd_trans d dv
  · intro test
    obtain ⟨a,f,b,c,s,u,two,one⟩ := (both_four hm).mpr test
    obtain rfl := (shared_parameters (by decide) s u two one).1
    have dv : 1*a*b*c ∣ 4*a*b*c := by
      rw [one_mul,show 4*a*b*c = 4*(a*b*c) by ring]
      exact dvd_mul_left _ _
    exact ⟨a,b,c,s,.inl ⟨two,dvd_trans dv one⟩⟩

end ErdosStraus.Placement
