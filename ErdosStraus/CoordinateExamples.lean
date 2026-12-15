module

public import ErdosStraus.CoordinateExact
public import ErdosStraus.CoordinateSquare
import ErdosStraus.CheckRound
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.IntervalCases

/-!
Explicit checks for the height theorem. At the last prime we exclude
every marked entry of every representation without listing triples.
Only the reduction for degree at most two is used here.
-/
public section
namespace ErdosStraus.Coordinate.Examples
open scoped NumberTheorySymbols
open ErdosStraus.CheckRound
set_option maxHeartbeats 4000000

-- Lucas witnesses for the large primes, checked recursively down to
-- the small factors at which trial division via norm_num suffices.
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p2876161 : Nat.Prime 2876161 :=
  lucas 22 [(2, 8), (3, 1), (5, 1), (7, 1), (107, 1)]
    ⟨p2,p3,p5,p7,p107,trivial⟩ (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p139819681 : Nat.Prime 139819681 :=
  lucas 47 [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (97, 1)]
    ⟨p2,p3,p5,p7,p11,p13,p97,trivial⟩ (by decide +kernel)
private theorem p34954921 : Nat.Prime 34954921 :=
  lucas 19 [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (97, 1)]
    ⟨p2,p3,p5,p7,p11,p13,p97,trivial⟩ (by decide +kernel)
private theorem p104864761 : Nat.Prime 104864761 :=
  lucas 17 [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (97, 1)]
    ⟨p2,p3,p5,p7,p11,p13,p97,trivial⟩ (by decide +kernel)
private theorem p17477461 : Nat.Prime 17477461 :=
  lucas 2 [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (97, 1)]
    ⟨p2,p3,p5,p7,p11,p13,p97,trivial⟩ (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p683 : Nat.Prime 683 := by norm_num
private theorem p241783 : Nat.Prime 241783 :=
  lucas 5 [(2, 1), (3, 1), (59, 1), (683, 1)]
    ⟨p2,p3,p59,p683,trivial⟩ (by decide +kernel)
private theorem p5319227 : Nat.Prime 5319227 :=
  lucas 2 [(2, 1), (11, 1), (241783, 1)]
    ⟨p2,p11,p241783,trivial⟩ (by decide +kernel)
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p2467 : Nat.Prime 2467 :=
  lucas 2 [(2, 1), (3, 2), (137, 1)]
    ⟨p2,p3,p137,trivial⟩ (by decide +kernel)
private theorem p787 : Nat.Prime 787 := by norm_num
private theorem p4723 : Nat.Prime 4723 :=
  lucas 2 [(2, 1), (3, 1), (787, 1)]
    ⟨p2,p3,p787,trivial⟩ (by decide +kernel)
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p4519 : Nat.Prime 4519 :=
  lucas 3 [(2, 1), (3, 2), (251, 1)]
    ⟨p2,p3,p251,trivial⟩ (by decide +kernel)
private theorem p786307 : Nat.Prime 786307 :=
  lucas 13 [(2, 1), (3, 1), (29, 1), (4519, 1)]
    ⟨p2,p3,p29,p4519,trivial⟩ (by decide +kernel)

theorem near_boundary :
    Nat.Prime 401 ∧ Represents 401 135 390 281502 ∧ Quadratic 401 4 135 ∧
    ¬ AtOne (Short 401 4) 135 390 281502 := by
  refine ⟨p401,by unfold Represents; decide +kernel,
    ⟨3,0,1,4,by decide +kernel⟩,?_⟩
  rintro (w | w | w) <;> rcases w with ⟨a,ha,le,e⟩ | ⟨t,ht,e,s⟩
  all_goals omega

theorem boundary_840 :
    Nat.Prime 2876161 ∧ 2876161%840 = 1 ∧
    Represents 2876161 739585 25884540 692805301419924 ∧
    Quadratic 2876161 35 739585 ∧
    ¬ AtOne (Short 2876161 35) 739585 25884540 692805301419924 := by
  refine ⟨p2876161,by decide,by unfold Represents; decide +kernel,
    ⟨35,0,9,26,by decide +kernel⟩,?_⟩
  rintro (w | w | w) <;> rcases w with ⟨a,ha,le,e⟩ | ⟨t,ht,e,s⟩
  all_goals omega

private def Positive (q B : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ B → J((r : ℤ) | q) = 1

variable {p q B T x y z : ℕ}

private theorem prime_sign (hp : p.Prime) (e : J((p : ℤ) | q) = 1) : Positive q p := by
  intro r hr dv
  rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp dv]

private theorem mul (a : Positive q B) (b : Positive q T) : Positive q (B*T) := by
  intro r hr d
  exact (hr.dvd_mul.mp d).elim (a r hr) (b r hr)

private theorem blocked (hq : q%4 = 3) (hb : 0 < B)
    (pos : Positive q B) (hy : 0 < y) (hz : 0 < z)
    (eq : q*y*z = B*(y+z)) : False := by
  obtain ⟨r,hr,d,neg⟩ := negative_of_split hq hb hy hz eq (positive_left hb pos)
  rw [pos r hr d] at neg
  contradiction

private theorem left (o : Occurs p x) (hp : 0 < p) (shift : 4*x = p+q)
    (hq : q%4 = 3) (pos : Positive q (p*x)) : False := by
  obtain ⟨hx,y,z,hy,hz,e⟩ := o
  exact blocked hq (Nat.mul_pos hp hx) pos hy hz (slice_equation shift e)

private theorem right (o : Occurs p (p*T)) (shift : 4*T = p*q+1)
    (hq : q%4 = 3) (pos : Positive q T) : False := by
  obtain ⟨y,z,hy,hz,e⟩ := o.scaled_residual (Q := p*q) (by omega)
  rw [mul_assoc p q,mul_assoc p,mul_assoc p] at e
  exact blocked hq (Nat.pos_of_mul_pos_left o.1) pos hy hz
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right o.1) e)

abbrev P : ℕ := 139819681

theorem least_nonresidue :
    (∀ a : ℕ, 0 < a → a < 47 → J((a : ℤ) | P) = 1) ∧ J(47 | P) = -1 := by
  constructor
  · intro a ha b
    interval_cases a <;> norm_num [P]
  · norm_num [P]

private theorem no_left (o : Occurs P x) (b : q ≤ 11) (e : 4*x = P+q) : False := by
  have c : q = 3 ∨ q = 7 ∨ q = 11 := by unfold P at e; omega
  apply left o (by decide) e (by omega)
  rcases c with rfl | rfl | rfl
  · have : x = 34954921 := by unfold P at e; omega
    rw [this]
    exact mul (prime_sign p139819681 (by norm_num)) (prime_sign p34954921 (by norm_num))
  · have : x = 2*17477461 := by unfold P at e; omega
    rw [this]
    exact mul (prime_sign p139819681 (by norm_num))
      (mul (prime_sign p2 (by norm_num)) (prime_sign p17477461 (by norm_num)))
  · have : x = 3*2467*4723 := by unfold P at e; omega
    rw [this]
    exact mul (prime_sign p139819681 (by norm_num))
      (mul (mul (prime_sign p3 (by norm_num)) (prime_sign p2467 (by norm_num)))
        (prime_sign p4723 (by norm_num)))

private theorem no_right (o : Occurs P (P*T)) (b : q ≤ 11)
    (e : 4*T = P*q+1) : False := by
  have three : P*q%4 = 3 := by omega
  rw [Nat.mul_mod,show P%4 = 1 by decide,one_mul,Nat.mod_mod] at three
  have c : q = 3 ∨ q = 7 ∨ q = 11 := by omega
  apply right o e three
  rcases c with rfl | rfl | rfl
  · have : T = 104864761 := by unfold P at e; omega
    rw [this]
    exact prime_sign p104864761 (by norm_num)
  · have : T = 2*23*5319227 := by unfold P at e; omega
    rw [this]
    exact mul (mul (prime_sign p2 (by norm_num)) (prime_sign p23 (by norm_num)))
      (prime_sign p5319227 (by norm_num))
  · have : T = 3*163*786307 := by unfold P at e; omega
    rw [this]
    exact mul (mul (prime_sign p3 (by norm_num)) (prime_sign p163 (by norm_num)))
      (prime_sign p786307 (by norm_num))

/-- An explicit soluble prime excludes all linear and quadratic
denominators of height at most eleven, with signed coefficients. -/
theorem obstruction :
    Nat.Prime P ∧ P%840 = 1 ∧ 300*11^5 < P ∧
    Represents P 35281602 3775131387 4933062336808962 ∧
    ∀ w : ℕ, Occurs P w → ¬ Quadratic P 11 w := by
  refine ⟨p139819681,by decide,by decide,by unfold Represents P; decide +kernel,?_⟩
  intro w o rule
  have res : Residues P 11 := fun a pos le => least_nonresidue.1 a pos (by omega)
  have sh := (res.quadratic_iff_outer p139819681 (by decide) (by decide) (by decide) o).mp rule
  rcases sh with ⟨q,_,le,e⟩ | ⟨T,q,_,le,rfl,e⟩
  · exact no_left o le e
  · exact no_right o le e

end ErdosStraus.Coordinate.Examples
