module

public import ErdosStraus
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination

/-!
Families for *every* positive exponent of a prime, including the prime
itself. A row stores all three p-free parts. The power attached to each
one is explicit in Represents, so a collision after stripping can be
tested even if the exponents and numerators differ.
-/
public section
namespace ErdosStraus.Tower

inductive Column
  | a | b | c
  deriving DecidableEq

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ

@[expose] def Row.entry (r : Row) : Column → ℕ
  | .a => r.a
  | .b => r.b
  | .c => r.c

@[expose] def Strict (m N x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ m*x*y*z = N*(y*z+x*z+x*y)

/-- At exponent one the first two parts exchange places. -/
@[expose] def Row.Represents (r : Row) (p m n : ℕ) : Prop :=
  (∀ j, p.Coprime (r.entry j)) ∧
    (n = 1 → Strict m p r.b (p*r.a) (p*r.c)) ∧
    (2 ≤ n → Strict m (p^n) r.a (p^(n-1)*r.b) (p^n*r.c))

/-- K solutions for each m/pⁿ with 1 ≤ m ≤ M, n ≥ 1. Over the entire
infinite array, equality of p-free parts recovers all four indices. -/
@[expose] def Towers (p M K : ℕ) : Prop :=
  ∃ R : ℕ → ℕ → Fin K → Row,
    (∀ m n, 0 < m → m ≤ M → 0 < n → ∀ i, (R m n i).Represents p m n) ∧
    ∀ m n m' n', 0 < m → m ≤ M → 0 < n → 0 < m' → m' ≤ M → 0 < n' →
      ∀ i i' j j', (R m n i).entry j = (R m' n' i').entry j' →
        m = m' ∧ n = n' ∧ i = i' ∧ j = j'

variable {p m M n K a b c u v q L X : ℕ}

theorem Towers.solvable (t : Towers p M K) (four : 4 ≤ M) (one : 0 < K) (hn : 0 < n) :
    Solvable (p^n) := by
  obtain ⟨R,h,_⟩ := t
  obtain ⟨_,h1,h2⟩ := h 4 n (by decide) four hn ⟨0,one⟩
  rcases Nat.eq_or_lt_of_le hn with eq | lt
  · rw [← eq,pow_one]
    obtain ⟨x,y,z,w⟩ := h1 eq.symm
    exact ⟨_,_,_,x,x.trans y,(x.trans y).trans z,w⟩
  obtain ⟨x,y,z,w⟩ := h2 lt
  exact ⟨_,_,_,x,x.trans y,(x.trans y).trans z,w⟩

/-- A divisor q of vp+1 with the required residue and a small extra
congruence for separating the numerators. -/
@[expose] def Admissible (p L v X q : ℕ) : Prop :=
  2*L*(v+1) < q ∧ L*q+1 < p ∧ q ∣ v*p+1 ∧ v*L ∣ X+q ∧
    q ≡ 1 [MOD 2*(v*L)+1]

@[expose] def base (p n : ℕ) := if n = 1 then 1 else p^n

/-- The identities common to both cases. X is one or the full power.
The numerator m can be any divisor of the common numerator L. -/
structure Data (p m v X q : ℕ) (r : Row) : Prop where
  start : m*r.a = X+q
  ratio : v*r.b = r.c
  finish : q*r.c = r.a*(v*p+1)

theorem prime_identity (ha : m*a = 1+q) (hv : v*b = c) (hc : q*c = a*(v*p+1)) :
    m*b*(p*a)*(p*c) = p*((p*a)*(p*c)+b*(p*c)+b*(p*a)) := by
  linear_combination p^2*b*c*ha + p^2*b*hc + p^3*a*hv

theorem power_identity (ha : m*a = p*u+q) (hv : v*b = c) (hc : q*c = a*(v*p+1)) :
    m*a*(u*b)*(p*u*c) = p*u*((u*b)*(p*u*c)+a*(p*u*c)+a*(u*b)) := by
  linear_combination p*u^2*b*c*ha + p*u^2*b*hc + p^2*u^2*a*hv

/-- Compute the parts before scaling to a smaller numerator. -/
@[expose] def make (p L v X q : ℕ) : Row :=
  let a := (X+q)/L
  let u := (v*p+1)/q
  ⟨a,a/v*u,a*u⟩

@[expose] def Row.scale (r : Row) (s : ℕ) : Row := ⟨s*r.a,s*r.b,s*r.c⟩

theorem make_data (hl : 0 < L) (hv : 0 < v) (ad : Admissible p L v X q) :
    Data p L v X q (make p L v X q) := by
  obtain ⟨l,_,dv,⟨d,e⟩,_⟩ := ad
  have eq : (X+q)/L = v*d := by
    rw [e,mul_comm v,mul_assoc,Nat.mul_div_cancel_left _ hl]
  unfold make
  simp only [eq]
  constructor
  · dsimp
    rw [e,mul_comm v L,mul_assoc]
  · dsimp
    rw [Nat.mul_div_cancel_left _ hv,← mul_assoc]
  · dsimp
    rw [mul_left_comm q,Nat.mul_div_cancel' dv]

variable {s : ℕ} {r : Row}

theorem Data.scale (d : Data p L v X q r) (e : m*s = L) :
    Data p m v X q (r.scale s) := by
  unfold Row.scale
  constructor <;> dsimp
  · rw [← mul_assoc,e,d.start]
  · rw [mul_left_comm,d.ratio]
  · rw [mul_left_comm,d.finish,mul_assoc]

theorem Data.last (d : Data p L v X q r) (hq : 0 < q) (hu : q*u = v*p+1) :
    r.c = r.a*u := by
  apply Nat.eq_of_mul_eq_mul_left hq
  rw [d.finish,← hu,mul_left_comm]

theorem Data.expanded (d : Data p L v X q r) (hq : 0 < q) (hu : q*u = v*p+1) :
    L*r.c = X*u+(v*p+1) := by
  rw [d.last hq hu,← mul_assoc,d.start,add_mul,hu]

end ErdosStraus.Tower
