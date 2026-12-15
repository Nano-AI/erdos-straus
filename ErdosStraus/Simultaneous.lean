module

public import ErdosStraus.TypeIWindow
public import ErdosStraus.Contradiction
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A simultaneous obstruction for the union of the earlier four searches
and the five windows. The final theorem takes a special case of Dickson's
conjecture as a hypothesis. No primality conjecture is added as an axiom. -/
public section
namespace ErdosStraus
open scoped NumberTheorySymbols

/-- A special case of Dickson's conjecture. The finitely many linear
forms i*n+1 have no fixed prime divisor since they all equal 1 at n = 0. -/
def PrimeRays : Prop :=
  ∀ R N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i : ℕ, 0 < i → i ≤ R → (i*n+1).Prime

private theorem linear_sign (s b p : ℕ) :
    J(((s*p+b : ℕ) : ℤ) | p) = J((b : ℤ) | p) := by
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  push_cast
  rw [show (b : ℤ) - (s*p+b) = -(s * (p : ℤ)) by ring,dvd_neg]
  exact dvd_mul_left _ _

/-- If small integers have positive sign and sp+b has a prime cofactor
after s+b is removed, every prime factor of sp+b has positive sign. -/
private theorem cofactor_sign {p M s b q : ℕ}
    (small : ∀ i : ℕ, 0 < i → i ≤ M → J((i : ℤ) | p) = 1)
    (hb : 0 < b) (le : s+b ≤ M) (hq : q.Prime) (dv : q ∣ s*p+b)
    (fac : ∃ w : ℕ, w.Prime ∧ s*p+b = (s+b)*w) :
    J((q : ℤ) | p) = 1 := by
  obtain ⟨w,hw,e⟩ := fac
  rw [e] at dv
  rcases hq.dvd_mul.mp dv with ds | dw
  · exact small q hq.pos ((Nat.le_of_dvd (by omega) ds).trans le)
  have eq := linear_sign s b p
  rw [e,Nat.cast_mul,jacobiSym.mul_left,small _ (by omega) le,one_mul,
    small b hb (by omega)] at eq
  rwa [(Nat.dvd_prime hw).mp dw |>.resolve_left hq.ne_one]

/-- An unconditional obstruction at a given prime. Only the indicated
finite collection of linear forms needs to be checked. -/
theorem simultaneous_miss {p B : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (gt : 4*B < p)
    (small : ∀ i : ℕ, 0 < i → i ≤ 4*B+1 → J((i : ℤ) | p) = 1)
    (fac : ∀ s b : ℕ, 0 < s → 0 < b → s+b ≤ 4*B+1 →
      ∃ w : ℕ, w.Prime ∧ s*p+b = (s+b)*w)
    {j : ℕ} (hj : 0 < j) (le : j ≤ B) : ¬ DepthHit p j ∧ ¬ WindowHit p j := by
  have good {s b q : ℕ} (hs : 0 < s) (hb : 0 < b) (bound : s+b ≤ 4*B+1)
      (hq : q.Prime) (dv : q ∣ s*p+b) : J((q : ℤ) | p) = 1 :=
    cofactor_sign small hb bound hq dv (fac s b hs hb bound)
  have old : ¬ DepthHit p j := by
    intro hit
    obtain ⟨q,hq,neg,dv⟩ := depth_hit_nonresidue hp hm hj (by omega) hit
    suffices J((q : ℤ) | p) = 1 by omega
    rcases dv with x | m | z | pair
    · apply good (s := 1) (b := 4*j-1) (by decide) (by omega) (by omega) hq
      rw [show 1*p+(4*j-1) = 4*(p/4+j) by omega]
      exact Nat.dvd_mul_left_of_dvd x _
    · apply good (s := 4*j) (b := 1) (by omega) (by decide) (by omega) hq
      rwa [mul_right_comm]
    · apply good (s := 4*j-1) (b := 1) (by omega) (by decide) (by omega) hq
      have r : p*(4*j-1)%4 = 3 := by
        rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod]; omega
      rw [mul_comm,show p*(4*j-1)+1 = 4*((p*(4*j-1)+1)/4) by omega]
      exact Nat.dvd_mul_left_of_dvd z _
    · exact small q hq.pos ((Nat.le_of_dvd hj pair).trans (by omega))
  refine ⟨old,?_⟩
  rintro (x | t | z | prod)
  · exact old (Or.inl x)
  · have neg := split_hit_nonresidue hm hj t
    rw [small _ (by omega) (by omega)] at neg
    omega
  · exact old (Or.inr (Or.inr (Or.inl z)))
  obtain ⟨u,c,d,a,hu,hc,hd,ha,ap,eq,dv,route⟩ := prod
  have neg := product_nonresidue hp hm hu hc hd ha ap eq dv
  rcases route with g | h
  · have dl := Nat.le_of_dvd hj (show d ∣ j from ⟨c,by rw [mul_comm,g]⟩)
    rw [small d hd (by omega)] at neg
    omega
  have ul := Nat.le_of_dvd hj (show u ∣ j from ⟨c,h.symm⟩)
  have cl := Nat.le_of_dvd hj (show c ∣ j from ⟨u,by rw [mul_comm,h]⟩)
  have na : J((a : ℤ) | p) = -1 := by
    have e := linear_sign 1 a p
    rw [one_mul,← eq,h,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      jacobiSym.mul_left,jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),
      jacobiSym.mul_left,small j hj (by omega),neg] at e
    omega
  obtain ⟨q,hq,nq,dq⟩ := nonresidue_prime_factor ha na
  rw [mul_comm p u] at dv
  have := good hu hc (by omega) hq (dvd_trans dq dv)
  omega

private theorem prime_ray_misses (B N n : ℕ) (hn : N+(4*B+840) < n)
    (prime : ∀ i : ℕ, 0 < i → i ≤ (4*B+840)*(4*Nat.factorial (4*B+840)) →
      (i*n+1).Prime) :
    let p := 4*Nat.factorial (4*B+840)*n+1
    p.Prime ∧ N < p ∧ p%840 = 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ B → ¬ DepthHit p j ∧ ¬ WindowHit p j := by
  let M := 4*B+840
  let L := 4*Nat.factorial M
  have hl : 0 < L := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  change N+M < n at hn
  let p := L*n+1
  have big : n ≤ L*n := by simpa using Nat.mul_le_mul_right n hl
  have hp : p.Prime := prime L hl (by
    have pos : 1 ≤ M := by unfold M; omega
    simpa using Nat.mul_le_mul_right L pos)
  have rem {i : ℕ} (hi : 1 < i) (dv : i ∣ L) : p%i = 1 := by
    unfold p
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd dv n),
      zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hi]
  have cong : p%840 = 1 :=
    rem (by decide) (Nat.dvd_mul_left_of_dvd (Nat.dvd_factorial (by decide : 0 < 840)
      (by unfold M; omega : 840 ≤ M)) _)
  change p.Prime ∧ N < p ∧ p%840 = 1 ∧ _
  refine ⟨hp,by unfold p; unfold M at hn; omega,cong,?_⟩
  change ∀ j : ℕ, 0 < j → j ≤ B → ¬ DepthHit p j ∧ ¬ WindowHit p j
  intro j hj le
  apply simultaneous_miss hp (by omega) (by unfold p; unfold M at hn; omega) _ _ hj le
  · intro i hi bound
    have dvd : 4*i ∣ L := Nat.mul_dvd_mul_left 4 (Nat.dvd_factorial hi (by unfold M; omega))
    rw [jacobiSym.mod_right' i (Nat.odd_iff.mpr (by omega)),rem (by omega) dvd,
      jacobiSym.one_right]
  · intro s b hs hb bound
    have dv : s+b ∣ L := Nat.dvd_mul_left_of_dvd
      (Nat.dvd_factorial (by omega : 0 < s+b) (by unfold M; omega : s+b ≤ M)) _
    obtain ⟨k,he⟩ := dv
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
    have kl := Nat.le_of_dvd hl (show k ∣ L from ⟨s+b,by rw [mul_comm,← he]⟩)
    refine ⟨s*k*n+1,prime _ (by positivity) (Nat.mul_le_mul (by omega) kl),?_⟩
    unfold p
    rw [he]
    ring

/-- Conditional on PrimeRays, no fixed number of rounds suffices even
when using the union of the seven searches. -/
theorem unbounded_combined_misses (rays : PrimeRays) (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ B → ¬ DepthHit p j ∧ ¬ WindowHit p j := by
  let M := 4*B+840
  obtain ⟨n,hn,prime⟩ := rays (M*(4*Nat.factorial M)) (N+M)
  exact ⟨_,prime_ray_misses B N n hn prime⟩

/-- The same special case in an admissible progression n = r mod Q.
At Q the hypothesis rules out a fixed divisor. At any other prime one
may choose n = 0 modulo that prime by the Chinese remainder theorem. -/
def PrimeRaysInProgressions : Prop :=
  ∀ R N Q r : ℕ, Q.Prime → (∀ i : ℕ, 0 < i → i ≤ R → ¬ Q ∣ i*r+1) →
    ∃ n : ℕ, N < n ∧ n ≡ r [MOD Q] ∧ ∀ i : ℕ, 0 < i → i ≤ R → (i*n+1).Prime

-- Force a later split with d = L and t = L*e. The auxiliary prime
-- Q = 4*L*e-1 is large enough that the prescribed class is admissible.
private theorem later_split_class {L R : ℕ} (hl : 0 < L) :
    ∃ Q r e : ℕ, Q.Prime ∧ 0 < e ∧ (∀ i : ℕ, 0 < i → i ≤ R → ¬ Q ∣ i*r+1) ∧
      ∀ n : ℕ, n ≡ r [MOD Q] → SplitHit (L*n+1) (L*e) := by
  let D := 4*L+1
  have co : (4*L-1).Coprime (4*L) := by
    have h : (4*L-1).Coprime (4*L-1+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega)] at h
  obtain ⟨Q,gt,hq,mod⟩ := Nat.forall_exists_prime_gt_and_modEq (R*D+D)
    (by omega : 4*L ≠ 0) co
  have qd : D ≤ Q := by omega
  have dv : 4*L ∣ Q+1 :=
    ((mod.add_right 1).dvd_iff (dvd_refl _)).mpr (by
      rw [Nat.sub_add_cancel (by omega)])
  obtain ⟨e,eq⟩ := dv
  have he : 0 < e := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at eq; omega)
  let r := 4*e*(Q-D)
  have div : Q ∣ L*r+D := by
    refine ⟨Q-D+1,?_⟩
    calc
      _ = (4*L*e)*(Q-D)+D := by unfold r; ring
      _ = _ := by rw [← eq,add_mul,one_mul,mul_add Q _ 1,mul_one]; omega
  refine ⟨Q,r,e,hq,he,?_,?_⟩
  · intro i hi bound bad
    have low : L < i*D := by
      have h := Nat.mul_le_mul_right D (show 1 ≤ i from hi)
      rw [one_mul] at h
      unfold D at h ⊢; omega
    have high := Nat.mul_le_mul_right D bound
    have diff : Q ∣ i*D-L := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd bad L)).mpr
      rw [show L*(i*r+1)+(i*D-L) = i*(L*r+D) by
        rw [mul_add L,mul_one,add_assoc,Nat.add_sub_of_le low.le]; ring]
      exact Nat.dvd_mul_left_of_dvd div i
    exact (by have := Nat.le_of_dvd (by omega) diff; omega)
  · intro n rem
    refine ⟨L,L*e^2,by ring,?_⟩
    rw [show 4*(L*e)-1 = Q by rw [← mul_assoc,← eq]; omega,
      show L*n+1+4*L = L*n+D by unfold D; omega]
    exact (((rem.mul_left L).add_right D).dvd_iff (dvd_refl Q)).mpr div

/-- Conditional on the progression case of Dickson, the misses can
occur at arbitrarily large primes that DO have a solution. -/
theorem solvable_after_combined_misses (rays : PrimeRaysInProgressions) (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p%840 = 1 ∧ Solvable p ∧
      (∀ j : ℕ, 0 < j → j ≤ B → ¬ DepthHit p j ∧ ¬ WindowHit p j) ∧
      ∃ t : ℕ, B < t ∧ SplitHit p t := by
  let M := 4*B+840
  let L := 4*Nat.factorial M
  have hl : 0 < L := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨Q,r,e,hq,he,adm,late⟩ := later_split_class (R := M*L) hl
  obtain ⟨n,hn,rem,prime⟩ := rays (M*L) (N+M) Q r hq adm
  obtain ⟨hp,gt,cong,miss⟩ := prime_ray_misses B N n hn prime
  have hit := late n rem
  have ht := Nat.mul_pos hl he
  refine ⟨_,hp,gt,cong,split_hit_solvable hp.pos ht hit,miss,L*e,?_,hit⟩
  by_contra! le
  exact (miss _ ht le).2 (Or.inr (Or.inl hit))

end ErdosStraus
