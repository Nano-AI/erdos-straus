module

public import ErdosStraus.Depth
public import Mathlib.Tactic.Primality.Lucas
import Mathlib.Algebra.GCDMonoid.Nat

/-! Small checkers for individual counterexamples to a round bound.
They rely on factorizations and Lucas witnesses supplied by the caller. -/
public section
namespace ErdosStraus.CheckRound

@[expose] def Primes : List ℕ → Prop
  | [] => True
  | q::qs => q.Prime ∧ Primes qs

open Mathlib.Tactic.Primality in
/-- Supply a primitive root g, the factors of n−1, and their prime proofs. -/
theorem lucas {n : ℕ} (g : ℕ) (fs : List (ℕ × ℕ)) (ok : Primes (fs.map Prod.fst))
    (check : lucasCheck n g fs = true) : n.Prime := by
  refine prime_of_lucasCheck ?_ check
  clear check
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, Primes] at ok
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact ok.1
    · exact ih ok.2 q h

@[expose] def products : List ℕ → List ℕ
  | [] => [1]
  | q::qs => let ds := products qs; ds ++ ds.map (q * ·)

theorem member {qs : List ℕ} (ok : Primes qs) {d : ℕ}
    (hd : d ∣ qs.prod) : d ∈ products qs := by
  induction qs generalizing d with
  | nil =>
    simp only [List.prod_nil] at hd
    simp [products, Nat.eq_one_of_dvd_one hd]
  | cons q qs ih =>
    rw [Primes] at ok
    rw [List.prod_cons] at hd
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have h := ih ok.2 hj
    rw [products,List.mem_append]
    rcases (Nat.dvd_prime ok.1).mp hi with rfl | rfl
    · exact Or.inl (by simpa using h)
    · exact Or.inr (List.mem_map.mpr ⟨j,h,rfl⟩)

/-- Exclude all four routes in one round. The fourth has a separate
obstruction so its large factorization can be omitted. -/
theorem miss {p j : ℕ} (hp : p.Prime) (hmod : p%4 = 1)
    (hj : 0 < j) (upper : 4*j-1 < p) (pair : ¬ PairRoute p j)
    (xs ms zs : List ℕ) (px : Primes xs) (pm : Primes ms) (pz : Primes zs)
    (fx : xs.prod = p/4+j) (fm : ms.prod = 4*p*j+1)
    (fz : zs.prod = (p*(4*j-1)+1)/4)
    (noX : ∀ u ∈ products xs, ∀ v ∈ products xs,
      ¬ ((4*j-1) ∣ u+v ∨ (4*j-1) ∣ 1+4*u*v))
    (noM : ∀ f ∈ products ms, f % 4 = 3 → ¬ j ∣ ((f+1)/4)^2)
    (noZ : ∀ u ∈ products zs, ∀ v ∈ products zs,
      ¬ (4*j-1) ∣ (p*(4*j-1)+1)/4 + u*v) :
    ¬ DepthHit p j := by
  have shift : 4*(p/4+j) = p+(4*j-1) := by omega
  have lower : 2 < 4*j-1 := by omega
  rintro (hx | hm | ⟨Z,d,hs,_,_,hd,h⟩ | hit)
  · obtain ⟨u,v,hu,hv,h⟩ := (slice_iff_two_tests hp lower upper shift).mp hx
    rw [← fx] at hu hv
    exact noX u (member px hu) v (member px hv) h
  · obtain ⟨Y,Z,hy,_,hf,hd⟩ := (multiplier_iff_factors hj).mp hm
    have dvd : 4*Y-1 ∣ ms.prod := ⟨4*Z-1,fm.trans hf.symm⟩
    have h := noM _ (member pm dvd) (by omega)
    rw [show (4*Y-1+1)/4 = Y by omega] at h
    exact h hd
  · have eq : Z = (p*(4*j-1)+1)/4 := by omega
    rw [pow_two,eq,← fz] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact noZ u (member pz hu) v (member pz hv) (eq ▸ h)
  · exact pair hit

end ErdosStraus.CheckRound
