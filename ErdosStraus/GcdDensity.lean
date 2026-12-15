module

public import ErdosStraus.GcdAvoid
public import ErdosStraus.PrimeRare
public import ErdosStraus.ReciprocalAP

/-!
Which common divisors occur. Fix g, a, u and the type. For almost every
prime p ≡ 1 modulo 4 the request is rich exactly when it is allowed.
With a = 1 this reads: every g in a fixed finite list is the gcd of a
Type II solution, and it is the gcd of a Type I solution exactly when
g is a nonsquare modulo p. The exceptional set has density zero and may
still be infinite.
-/
public section
noncomputable section
namespace ErdosStraus.GcdProfile
open Finset Filter Coordinate
open scoped Topology NumberTheorySymbols

variable {g a u r : ℕ} {v : Bool}

/-- One reduced class of p. The auxiliary primes q lie in the class chosen
by `choose_class`, and each one tests a single reduced class of p. -/
theorem rare_class (pg : 0 < g) (pa : 0 < a) (co : u.Coprime a) (hm : r%4 = 1)
    (cp : r.Coprime (4*g*a*a)) (al : Allowed r g v) (D : ℕ) :
    PrimeRare (fun p => p ≡ r [MOD 4*g*a*a] ∧ ¬Rich p g a u v D) := by
  classical
  have pos : 0 < 4*g*a*a := by positivity
  obtain ⟨z,cz,h⟩ := choose_class pg pa hm cp al u
  have key : ∀ q, ∃ t, q.Prime ∧ 4*g*a*a < q ∧ q ≡ z [MOD 4*g*a*a] →
      t.Coprime q ∧ ∀ p, p ≡ r [MOD 4*g*a*a] → p ≡ t [MOD q] →
        Test (left p v) (right p v) g a u q := by
    intro q
    by_cases c : q.Prime ∧ 4*g*a*a < q ∧ q ≡ z [MOD 4*g*a*a]
    · obtain ⟨t,ht⟩ := h q c.1 c.2.1 c.2.2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun c' => absurd c' c⟩
  choose t ht using key
  have base : PrimeRare (fun p => p.Prime ∧ p ≡ r [MOD 4*g*a*a] ∧ ¬Rich p g a u v D) := by
    apply Variance.rare_of_batches prime_sample_grows (fun q p => p ≡ t q [MOD q])
      (fun q => (q.totient : ℝ)⁻¹) (3*D+1)
    intro R
    obtain ⟨F,ok,mass⟩ := large_reciprocal_block_ap pos cz (4*g*a*a) R
    refine ⟨F,prime_residue_batch t ?_,mass.trans_le (sum_le_sum fun q hq => ?_),
      (F.sup id)^2+4*g*a*a,?_⟩
    · intro q hq
      obtain ⟨pr,rem,big⟩ := ok q hq
      exact ⟨pr,(ht q ⟨pr,big,rem⟩).1⟩
    · have tp := Nat.totient_pos.mpr (ok q hq).1.pos
      have le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) le
    · rintro p big ⟨hp,rem,miss⟩
      by_contra! hits
      apply miss
      apply rich_of_tests hp pg pa co (by omega)
        (W := successful F (fun q p => p ≡ t q [MOD q]) p) (by omega)
      intro q hq
      simp only [successful,mem_filter] at hq
      obtain ⟨mem,e⟩ := hq
      obtain ⟨pr,rq,bq⟩ := ok q mem
      have le : q ≤ F.sup id := le_sup (f := id) mem
      have sq := Nat.pow_le_pow_left le 2
      exact ⟨(ht q ⟨pr,bq,rq⟩).2 p rem e,bq,by omega⟩
  exact base.subset fun p hp h => ⟨hp,h⟩

/-- All reduced classes of p at once. -/
theorem rare_request (pg : 0 < g) (pa : 0 < a) (co : u.Coprime a) (v : Bool) (D : ℕ) :
    PrimeRare (fun p => p%4 = 1 ∧ Allowed p g v ∧ ¬Rich p g a u v D) := by
  classical
  have pos : 0 < 4*g*a*a := by positivity
  let F := (range (4*g*a*a)).filter
    (fun r => r.Coprime (4*g*a*a) ∧ r%4 = 1 ∧ Allowed r g v)
  have un := PrimeRare.finite_union F
    (fun r p => p ≡ r [MOD 4*g*a*a] ∧ ¬Rich p g a u v D)
    (fun r hr => rare_class pg pa co (mem_filter.mp hr).2.2.1 (mem_filter.mp hr).2.1
      (mem_filter.mp hr).2.2.2 D)
  have small : PrimeRare (fun p => p ≤ 4*g*a*a) := proportion_initial prime_sample_grows _
  apply PrimeRare.cover small un
  rintro p hp ⟨hm,al,bad⟩
  by_cases s : p ≤ 4*g*a*a
  · exact .inl s
  right
  have rem : p ≡ p%(4*g*a*a) [MOD 4*g*a*a] := (Nat.mod_modEq _ _).symm
  obtain ⟨h4,iff⟩ := allowed_class (v := v) hm rem
  have cop : (p%(4*g*a*a)).Coprime (4*g*a*a) := by
    rw [Nat.coprime_iff_gcd_eq_one,← rem.gcd_eq]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos (lt_of_not_ge s))
  exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),cop,h4,iff.mp al⟩,rem,bad⟩

/-- Outside a set of primes of relative density zero, every request
(g,a,u,type) from a fixed finite list is rich exactly when it is allowed. -/
theorem profile (L : Finset (ℕ × ℕ × ℕ × Bool))
    (ok : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2.1 ∧ x.2.2.1.Coprime x.2.1) (D : ℕ) :
    PrimeRare (fun p => p%4 = 1 ∧ ¬∀ x ∈ L,
      (Rich p x.1 x.2.1 x.2.2.1 x.2.2.2 D ↔ Allowed p x.1 x.2.2.2)) := by
  have un := PrimeRare.finite_union L
    (fun x p => p%4 = 1 ∧ Allowed p x.1 x.2.2.2 ∧ ¬Rich p x.1 x.2.1 x.2.2.1 x.2.2.2 D)
    (fun x hx => rare_request (ok x hx).1 (ok x hx).2.1 (ok x hx).2.2 _ D)
  apply un.subset
  rintro p - ⟨hm,bad⟩
  by_contra no
  apply bad
  intro x hx
  refine ⟨fun rich => (rich ∅ (by simp)).allowed hm,fun al => ?_⟩
  by_contra nr
  exact no ⟨x,hx,hm,al,nr⟩

/-- Every positive g in a fixed finite list is the gcd of a solution with
two multiples of p. It is the gcd of a solution with one multiple of p
exactly when g is a nonsquare modulo p. Both hold for all g in the list
outside a set of primes p ≡ 1 modulo 4 of relative density zero. -/
theorem gcd_profile (G : Finset ℕ) (pos : ∀ g ∈ G, 0 < g) :
    PrimeRare (fun p => p%4 = 1 ∧ ¬∀ g ∈ G,
      (∃ x y z, Represents p x (p*y) (p*z) ∧ Nat.gcd x (Nat.gcd (p*y) (p*z)) = g) ∧
      ((∃ x y z, Represents p (p*x) y z ∧ ¬p ∣ y ∧ ¬p ∣ z ∧
        Nat.gcd (p*x) (Nat.gcd y z) = g) ↔ J((g : ℤ) | p) = -1)) := by
  classical
  let L : Finset (ℕ × ℕ × ℕ × Bool) := G.biUnion fun g => {(g,1,0,true),(g,1,0,false)}
  have ok : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2.1 ∧ x.2.2.1.Coprime x.2.1 := by
    intro x hx
    obtain ⟨g,hg,m⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp m with rfl | m
    · exact ⟨pos g hg,one_pos,Nat.coprime_one_right _⟩
    · rw [mem_singleton.mp m]
      exact ⟨pos g hg,one_pos,Nat.coprime_one_right _⟩
  apply (profile L ok 0).subset
  rintro p hp ⟨hm,bad⟩
  refine ⟨hm,fun all => bad fun g hg => ?_⟩
  have two := (all (g,1,0,true) (mem_biUnion.mpr ⟨g,hg,by simp⟩)).mpr (.inl rfl)
  have one := all (g,1,0,false) (mem_biUnion.mpr ⟨g,hg,by simp⟩)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨b,c,r,-⟩ := two ∅ (by simp)
    have rep := r.rep hp.pos
    have gc := r.gcd hp
    simp only [left,right,ite_true,one_mul] at rep gc
    exact ⟨_,_,_,rep,gc⟩
  · rintro ⟨x,y,z,sol,ny,nz,rfl⟩
    exact one_sign hp hm sol ny nz
  · intro sign
    obtain ⟨b,c,r,-⟩ := one.mpr (.inr sign) ∅ (by simp)
    have rep := r.rep hp.pos
    have gc := r.gcd hp
    obtain ⟨-,-,fb,fc⟩ := r.free hp
    obtain ⟨fg,-,-,-⟩ := r.free hp
    simp only [left,right,Bool.false_eq_true,ite_false,one_mul] at rep gc
    refine ⟨_,_,_,rep,?_,?_,gc⟩
    · exact fun d => hp.ne_one (Nat.eq_one_of_dvd_one
        ((fg.mul_right (Nat.coprime_one_right _)).mul_right fc ▸ Nat.dvd_gcd dvd_rfl d))
    · exact fun d => hp.ne_one (Nat.eq_one_of_dvd_one
        ((fg.mul_right (Nat.coprime_one_right _)).mul_right fb ▸ Nat.dvd_gcd dvd_rfl d))

end ErdosStraus.GcdProfile
