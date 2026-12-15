module

public import ErdosStraus.PowerConstruction
public import Mathlib.Data.Nat.ModEq

/-!
Recovery of an exponent and a choice of divisor from a single
denominator after deleting the primes of the base.
-/
public section
namespace ErdosStraus.Powers

/-- u and v agree away from the primes of B. Either may have arbitrary
additional powers of any of those primes. -/
@[expose] def SameCore (B u v : ℕ) : Prop :=
  ∃ i j : ℕ, u ∣ v*B^i ∧ v ∣ u*B^j

/-- w is the part of u coprime to B. -/
@[expose] def Core (B u w : ℕ) : Prop :=
  B.Coprime w ∧ w ∣ u ∧ ∃ i : ℕ, u ∣ w*B^i

theorem SameCore.eq {B u v x y : ℕ} (h : SameCore B u v)
    (a : Core B u x) (b : Core B v y) : x = y := by
  obtain ⟨i,j,d,e⟩ := h
  obtain ⟨cx,dx,k,ex⟩ := a
  obtain ⟨cy,dy,l,ey⟩ := b
  apply Nat.dvd_antisymm
  · apply (cx.symm.pow_right (l+i)).dvd_of_dvd_mul_right
    rw [pow_add,← mul_assoc]
    exact dvd_trans (dvd_trans dx d) (Nat.mul_dvd_mul_right ey _)
  · apply (cy.symm.pow_right (k+j)).dvd_of_dvd_mul_right
    rw [pow_add,← mul_assoc]
    exact dvd_trans (dvd_trans dy e) (Nat.mul_dvd_mul_right ex _)

/-- A strictly ordered representation of m/N with its first denominator
coprime to B. -/
structure Row (B m N : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  pos : 0 < x
  xy : x < y
  yz : y < z
  cop : B.Coprime x
  eq : m*x*y*z = N*(y*z+x*z+x*y)

@[expose] def Row.entry {B m N : ℕ} (r : Row B m N) (w : ℕ) : Prop :=
  w = r.x ∨ w = r.y ∨ w = r.z

/-- Different triples, including triples from different powers, may not
share even one denominator up to multiplication and division by B-primes. -/
@[expose] def Across (B m : ℕ) (K : ℕ → ℕ) : Prop :=
  ∃ n₀ : ℕ, ∃ R : (n : ℕ) → n₀ ≤ n → Fin (K n) → Row B m (B^n),
    ∀ n j hn hj i l, n ≠ j ∨ i.val ≠ l.val →
      ∀ u v, (R n hn i).entry u → (R j hj l).entry v → ¬ SameCore B u v

/-- Auxiliary data for the construction, with m=C A, B=b^h and B^n=C P.
The fixed exponent E separates the first core from both later ones. -/
structure Choice (b h A C E n : ℕ) where
  P : ℕ
  L : ℕ
  d : ℕ
  k : ℕ
  a : ℕ
  c : ℕ
  base : 1 < b
  exp : 0 < h
  const_pos : 0 < C
  fixed_pos : 0 < E
  depth : E ≤ d
  value : (b^h)^n = C*P
  split : P = L*b^d
  left : b ∣ L
  sum : A*a = P+k
  product : k*c = b^d+1
  away : ¬ k ≡ 1 [MOD b^E]

namespace Choice
variable {b h A C E n j : ℕ} (r : Choice b h A C E n) (s : Choice b h A C E j)

@[expose] def f := r.a*r.c

theorem P_pos : 0 < r.P := by
  have := r.base
  exact Nat.pos_of_mul_pos_left (show 0 < C*r.P by rw [← r.value]; positivity)

theorem L_pos : 0 < r.L := Nat.pos_of_mul_pos_right
  (show 0 < r.L*b^r.d by rw [← r.split]; exact r.P_pos)

theorem k_pos : 0 < r.k := Nat.pos_of_mul_pos_right
  (show 0 < r.k*r.c by rw [r.product]; omega)

theorem a_pos : 0 < r.a := Nat.pos_of_mul_pos_left
  (show 0 < A*r.a by rw [r.sum]; exact Nat.add_pos_left r.P_pos _)

theorem c_pos : 0 < r.c := Nat.pos_of_mul_pos_left
  (show 0 < r.k*r.c by rw [r.product]; omega)

theorem b_div : b ∣ b^r.d := dvd_pow_self _ (r.fixed_pos.trans_le r.depth).ne'

theorem cop : b.Coprime r.k ∧ b.Coprime r.c := by
  rw [← Nat.coprime_mul_iff_right,r.product]
  exact Nat.Coprime.coprime_dvd_left r.b_div
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))

theorem cop_a : b.Coprime r.a := by
  have u : b.Coprime (A*r.a) := by
    obtain ⟨v,hv⟩ := dvd_trans r.left (show r.L ∣ r.P by rw [r.split]; exact dvd_mul_right _ _)
    rw [r.sum,hv,Nat.coprime_mul_left_add_right]
    exact r.cop.1
  exact (Nat.coprime_mul_iff_right.mp u).2

theorem cop_f : b.Coprime r.f := r.cop_a.mul_right r.cop.2

theorem identity : A*r.f = b^r.d*(r.L*r.c+1)+1 := by
  change A*(r.a*r.c) = _
  rw [← mul_assoc,r.sum,add_mul,r.product,r.split]
  ring

theorem mixed : r.a ≠ s.f := by
  intro eq
  apply r.away
  have d : b^E ∣ r.P := by
    rw [r.split]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ r.depth) _
  have e := dvd_mul_of_dvd_left (pow_dvd_pow b s.depth) (s.L*s.c+1)
  have a := (Nat.modEq_zero_iff_dvd.mpr d).add_right r.k
  have t := (Nat.modEq_zero_iff_dvd.mpr e).add_right 1
  rw [← r.sum,eq,s.identity,zero_add] at a
  rw [zero_add] at t
  exact a.symm.trans t

private theorem powers_equal {x y i l : ℕ} (hb : 1 < b)
    (cx : b.Coprime x) (cy : b.Coprime y) (e : b^i*x = b^l*y) :
    i = l ∧ x = y := by
  have d : b^i ∣ b^l := ((cy.symm.pow_right i).symm).dvd_of_dvd_mul_right (by
    rw [← e]; exact dvd_mul_right _ _)
  have g : b^l ∣ b^i := ((cx.symm.pow_right l).symm).dvd_of_dvd_mul_right (by
    rw [e]; exact dvd_mul_right _ _)
  have eq := (Nat.pow_right_injective hb) (Nat.dvd_antisymm d g)
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) e⟩

include r in
private theorem pos_base : 1 < b^h := r.base.trans_le (Nat.le_self_pow r.exp.ne' _)

theorem a_lt (lt : n < j) : r.a < s.a := by
  have big : 2*b^r.d ≤ r.P := by
    rw [r.split]
    exact Nat.mul_le_mul_right _ (r.base.trans_le (Nat.le_of_dvd r.L_pos r.left))
  have sm : r.k ≤ b^r.d+1 := Nat.le_of_dvd (by omega) ⟨r.c,r.product.symm⟩
  have grow : 2*r.P ≤ s.P := by
    apply Nat.le_of_mul_le_mul_left _ r.const_pos
    rw [mul_left_comm,← r.value,← s.value]
    calc
      _ ≤ (b^h)^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ r.pos_base
      _ ≤ _ := Nat.pow_le_pow_right (by have := r.base; positivity) lt
  have pow := Nat.le_of_dvd (by have := r.base; positivity) r.b_div
  have := s.k_pos
  have := r.base
  apply Nat.lt_of_mul_lt_mul_left (a := A)
  rw [r.sum,s.sum]
  omega

theorem recover_a (e : r.a = s.a) : n = j ∧ r.k = s.k := by
  have same : n = j := by
    rcases lt_trichotomy n j with l|z|l
    · exact (r.a_lt s l).ne e |>.elim
    · exact z
    · exact (s.a_lt r l).ne e.symm |>.elim
  subst j
  have pe := Nat.eq_of_mul_eq_mul_left r.const_pos (r.value.symm.trans s.value)
  have t := r.sum
  rw [e,s.sum,pe] at t
  exact ⟨rfl,Nat.add_left_cancel t.symm⟩

theorem recover_f (e : r.f = s.f) : n = j ∧ r.k = s.k := by
  have eq := r.identity
  rw [e,s.identity] at eq
  have cop_aux {j : ℕ} (v : Choice b h A C E j) : b.Coprime (v.L*v.c+1) :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left v.left _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  obtain ⟨d,left⟩ := powers_equal r.base (cop_aux r) (cop_aux s)
    (Nat.add_right_cancel eq.symm)
  have same : (b^h)^n*r.c = (b^h)^j*s.c := by
    rw [r.value,s.value,r.split,s.split,d,mul_assoc C,mul_assoc C,
      mul_right_comm r.L,mul_right_comm s.L,Nat.add_right_cancel left]
  obtain ⟨n_eq,c_eq⟩ := powers_equal r.pos_base (r.cop.2.pow_left h)
    (s.cop.2.pow_left h) same
  refine ⟨n_eq,Nat.eq_of_mul_eq_mul_right s.c_pos ?_⟩
  rw [s.product,← c_eq,r.product,d]

end Choice
end ErdosStraus.Powers
