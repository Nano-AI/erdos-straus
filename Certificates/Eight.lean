import ErdosStraus.Multiplier
import ErdosStraus.Largest
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.GCDMonoid.Nat

/-! Standalone certificate for a counterexample to an eight-round search
rule. Run after lake build with lake env lean Certificates/Eight.lean.
All factor lists, primality checks and divisor tests are kernel checked. -/
namespace ErdosStraus.Eight

open ErdosStraus
def trialBlock (n i : ℕ) : ℕ → Bool
  | 0 => n % i != 0
  | k+1 => decide (n < i*i) || (trialBlock n i k && trialBlock n (i+2^k) k)
theorem trial_ok {n i k : ℕ} (h : trialBlock n i k = true) :
    ∀ d, i ≤ d → d < i+2^k → d*d ≤ n → ¬ d ∣ n := by
  induction k generalizing i with
  | zero =>
    intro d hd hlt _
    have : d = i := by simp only [pow_zero] at hlt; omega
    simpa [trialBlock, Nat.dvd_iff_mod_eq_zero,this] using h
  | succ k ih =>
    intro d hd hlt hsq
    rw [trialBlock, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have := Nat.mul_le_mul hd hd
    rw [pow_succ] at hlt
    rcases h with h | ⟨h1,h2⟩
    · omega
    by_cases low : d < i+2^k
    · exact ih h1 d hd low hsq
    · exact ih h2 d (by omega) (by omega) hsq
theorem pc {n k : ℕ} (hn : 2 ≤ n) (big : n < (2+2^k)^2)
    (h : trialBlock n 2 k = true) : Nat.Prime n := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn,?_⟩
  intro d hd hlt
  have hh := Nat.le_sqrt.mp hlt
  apply trial_ok h d hd _ hh
  by_contra! hbad
  rw [pow_two] at big
  exact (not_le.mpr big) ((Nat.mul_le_mul hbad hbad).trans hh)

-- Split each divisor between the next prime and the remaining factors.
def products : List ℕ → List ℕ
  | [] => [1]
  | q::qs => let ds := products qs; ds ++ ds.map (q * ·)

def checked (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < (2 + 2^18)^2) && trialBlock n 2 18

theorem checked_prime {n : ℕ} (h : checked n = true) : Nat.Prime n := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  exact pc h.1.1 h.1.2 h.2

theorem member {qs : List ℕ} (ok : qs.all checked = true) {d : ℕ}
    (hd : d ∣ qs.prod) : d ∈ products qs := by
  induction qs generalizing d with
  | nil =>
    simp only [List.prod_nil] at hd
    simp [products, Nat.eq_one_of_dvd_one hd]
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.prod_cons] at hd
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have h := ih ok.2 hj
    rw [products,List.mem_append]
    rcases (Nat.dvd_prime (checked_prime ok.1)).mp hi with rfl | rfl
    · exact Or.inl (by simpa using h)
    · exact Or.inr (List.mem_map.mpr ⟨j,h,rfl⟩)

abbrev P : ℕ := 1411628761

def LastHit (v : ℕ) : Prop :=
  let Z := (P*v+1)/4
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ y < P*Z ∧
     4*x*y*(P*Z) = P*(y*(P*Z)+x*(P*Z)+x*y)

def RoundHit (j : ℕ) : Prop :=
  Slice P (P/4+j) ∨ AtMultiplier P j ∨ LastHit (4*j-1)

-- A certificate rules out the sum/product tests at x, the factorization at
-- m, and the divisors of Z² at z. All three are necessary conditions.
theorem miss {j : ℕ} (hp : P.Prime) (hj : 0 < j) (hj' : j ≤ 8)
    (xs ms zs : List ℕ)
    (prime : (xs ++ ms ++ zs).all checked = true)
    (fx : xs.prod = P/4+j) (fm : ms.prod = 4*P*j+1)
    (fz : zs.prod = (P*(4*j-1)+1)/4)
    (noX : ∀ u ∈ products xs, ∀ v ∈ products xs,
      ¬ ((4*j-1) ∣ u+v ∨ (4*j-1) ∣ 1+4*u*v))
    (noM : ∀ f ∈ products ms, f % 4 = 3 → ¬ j ∣ ((f+1)/4)^2)
    (noZ : ∀ u ∈ products zs, ∀ v ∈ products zs,
      ¬ (4*j-1) ∣ (P*(4*j-1)+1)/4 + u*v) :
    ¬ RoundHit j := by
  simp only [List.all_append,Bool.and_eq_true] at prime
  have shift : 4*(P/4+j) = P+(4*j-1) := by unfold P; omega
  have lower : 2 < 4*j-1 := by omega
  have upper : 4*j-1 < P := by unfold P; omega
  rintro (hx | hm | hz)
  · obtain ⟨u,v,hu,hv,h⟩ := (slice_iff_two_tests hp lower upper shift).mp hx
    rw [← fx] at hu hv
    exact noX u (member prime.1.1 hu) v (member prime.1.1 hv) h
  · obtain ⟨Y,Z,hy,_,hf,hd⟩ := (multiplier_iff_factors hj).mp hm
    have dvd : 4*Y-1 ∣ ms.prod := ⟨4*Z-1,fm.trans hf.symm⟩
    have h := noM _ (member prime.1.2 dvd) (by omega)
    rw [show (4*Y-1+1)/4 = Y by omega] at h
    exact h hd
  · have shift' : 4*((P*(4*j-1)+1)/4) = P*(4*j-1)+1 := by unfold P; omega
    obtain ⟨d,_,_,hd,h⟩ := (last_iff_divisor hp.pos (by omega) shift').mp hz
    rw [pow_two,← fz] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact noZ u (member prime.2 hu) v (member prime.2 hv) h

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem p_prime : Nat.Prime P := checked_prime (by decide +kernel)

theorem miss1 : ¬ RoundHit 1 := by
  apply miss p_prime (by decide) (by decide)
    [7, 13, 3878101] [5, 1129303009] [21031, 50341]
  all_goals decide +kernel

theorem miss2 : ¬ RoundHit 2 := by
  apply miss p_prime (by decide) (by decide)
    [2, 2, 2, 11, 43, 93263] [3, 3, 11, 3001, 38011] [2, 2, 617587583]
  all_goals decide +kernel

theorem miss3 : ¬ RoundHit 3 := by
  apply miss p_prime (by decide) (by decide)
    [3, 23, 31, 164987] [7, 19, 127365001] [3, 1013, 1277387]
  all_goals decide +kernel

theorem miss4 : ¬ RoundHit 4 := by
  apply miss p_prime (by decide) (by decide)
    [2, 176453597] [22586060177] [2, 2646803927]
  all_goals decide +kernel

theorem miss5 : ¬ RoundHit 5 := by
  apply miss p_prime (by decide) (by decide)
    [5, 397, 177787] [3, 9410858407] [5, 7, 11, 17416199]
  all_goals decide +kernel

theorem miss6 : ¬ RoundHit 6 := by
  apply miss p_prime (by decide) (by decide)
    [2, 2, 3, 2281, 12893] [5, 313, 4327, 5003] [2, 2, 2, 2, 2, 3, 84550681]
  all_goals decide +kernel

theorem miss7 : ¬ RoundHit 7 := by
  apply miss p_prime (by decide) (by decide)
    [19, 199, 93337] [39525605309] [9528494137]
  all_goals decide +kernel

theorem miss8 : ¬ RoundHit 8 := by
  apply miss p_prime (by decide) (by decide)
    [2, 7, 173, 145709] [3, 41, 367253011] [2, 19, 71, 227, 17863]
  all_goals decide +kernel

theorem first_eight_fail {j : ℕ} (h : 1 ≤ j) (h' : j ≤ 8) : ¬ RoundHit j := by
  have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact miss1
  · exact miss2
  · exact miss3
  · exact miss4
  · exact miss5
  · exact miss6
  · exact miss7
  · exact miss8

theorem ninth_works : RoundHit 9 :=
  Or.inr (Or.inr ⟨626992470,807304030,by decide,by decide,by decide,by decide⟩)

theorem still_solvable : Solvable P :=
  ⟨626992470,807304030,17436087890573864499,by decide,by decide,by decide,by decide⟩

#print axioms first_eight_fail
#print axioms ninth_works
#print axioms still_solvable
end ErdosStraus.Eight
