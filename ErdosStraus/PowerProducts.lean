module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
A lower bound for the number of subproducts in *each attained residue*
of a product of distinct primes. No assumption of coprimality with the
modulus is needed. The support can grow at most m−1 times; at every
other step the minimum nonzero count at least doubles.
-/
public section
namespace ErdosStraus.Powers
open Finset
variable {m n q : ℕ} {s : Finset ℕ}

@[expose] def support (m n : ℕ) : Finset (ZMod m) :=
  n.divisors.image fun d : ℕ => (d : ZMod m)

@[expose] def fiber (n : ℕ) (a : ZMod m) : Finset ℕ :=
  n.divisors.filter fun d => (d : ZMod m) = a

theorem mem_support {a : ZMod m} (hn : 0 < n) :
    a ∈ support m n ↔ ∃ d : ℕ, d ∣ n ∧ (d : ZMod m) = a := by
  simp [support,hn.ne']

theorem mem_fiber {a : ZMod m} {d : ℕ} (hn : 0 < n) :
    d ∈ fiber n a ↔ d ∣ n ∧ (d : ZMod m) = a := by
  simp [fiber,hn.ne']

private theorem extends_left (hn : 0 < n) (hq : 0 < q) (a : ZMod m) :
    fiber n a ⊆ fiber (q*n) a := by
  intro d hd
  obtain ⟨dvd,h⟩ := (mem_fiber hn).mp hd
  exact (mem_fiber (Nat.mul_pos hq hn)).mpr ⟨dvd_trans dvd (dvd_mul_left _ _),h⟩

private theorem extends_right (hn : 0 < n) (hq : 0 < q) (a : ZMod m) :
    (fiber n a).image (q*·) ⊆ fiber (q*n) ((q : ZMod m)*a) := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  obtain ⟨dvd,h⟩ := (mem_fiber hn).mp he
  exact (mem_fiber (Nat.mul_pos hq hn)).mpr
    ⟨Nat.mul_dvd_mul_left _ dvd,by rw [Nat.cast_mul,h]⟩

private theorem right_card (hq : 0 < q) (a : ZMod m) :
    ((fiber n a).image (q*·)).card = (fiber n a).card :=
  card_image_iff.mpr fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hq e

private theorem support_grows (hn : 0 < n) (hq : 0 < q) :
    support m n ⊆ support m (q*n) := by
  intro a ha
  obtain ⟨d,dvd,eq⟩ := (mem_support hn).mp ha
  exact (mem_support (Nat.mul_pos hq hn)).mpr ⟨d,dvd_trans dvd (dvd_mul_left _ _),eq⟩

private theorem stable_preimage (hn : 0 < n) (hq : q.Prime) (nd : ¬q ∣ n)
    (same : support m (q*n) = support m n) {a : ZMod m} (ha : a ∈ support m n) :
    ∃ b ∈ support m n, (q : ZMod m)*b = a := by
  have u : IsUnit (q : ZMod m) := by
    rw [ZMod.isUnit_iff_coprime,hq.coprime_iff_not_dvd]
    intro dm
    have j : (q : ZMod m) ∈ support m n := by
      rw [← same]
      exact (mem_support (Nat.mul_pos hq.pos hn)).mpr ⟨q,dvd_mul_right _ _,rfl⟩
    obtain ⟨d,dd,e⟩ := (mem_support hn).mp j
    exact nd (dvd_trans ((((ZMod.natCast_eq_natCast_iff _ _ _).mp e).dvd_iff dm).mpr
      (dvd_refl q)) dd)
  have perm : (support m n).image ((q : ZMod m)*·) = support m n := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨d,dd,rfl⟩ := (mem_support hn).mp hc
      rw [← same]
      exact (mem_support (Nat.mul_pos hq.pos hn)).mpr
        ⟨q*d,Nat.mul_dvd_mul_left _ dd,Nat.cast_mul q d⟩
    · rw [card_image_iff.mpr u.mul_right_injective.injOn]
  exact mem_image.mp (by rwa [perm] : a ∈ (support m n).image ((q : ZMod m)*·))

private theorem stable_count (hn : 0 < n) (hq : q.Prime) (nd : ¬q ∣ n)
    {a b : ZMod m} (eq : (q : ZMod m)*b = a) :
    (fiber n a).card + (fiber n b).card ≤ (fiber (q*n) a).card := by
  have dis : Disjoint (fiber n a) ((fiber n b).image (q*·)) := by
    rw [disjoint_left]
    intro d hd he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact nd (dvd_trans (dvd_mul_right _ _) ((mem_fiber hn).mp hd).1)
  have inc : (fiber n a) ∪ ((fiber n b).image (q*·)) ⊆ fiber (q*n) a :=
    union_subset (extends_left hn hq.pos a) (eq ▸ extends_right hn hq.pos b)
  have h := card_le_card inc
  rwa [card_union_of_disjoint dis,right_card hq.pos] at h

private theorem growth_count (hn : 0 < n) (hq : q.Prime) {a : ZMod m}
    (ha : a ∈ support m (q*n)) :
    ∃ b ∈ support m n, (fiber n b).card ≤ (fiber (q*n) a).card := by
  obtain ⟨d,dd,rfl⟩ := (mem_support (Nat.mul_pos hq.pos hn)).mp ha
  obtain ⟨r,u,dr,du,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dd
  refine ⟨u,(mem_support hn).mpr ⟨u,du,rfl⟩,?_⟩
  rcases (Nat.dvd_prime hq).mp dr with rfl | rfl
  · rw [one_mul]
    exact card_le_card (extends_left hn hq.pos _)
  · rw [Nat.cast_mul]
    have h := card_le_card (extends_right hn hq.pos (u : ZMod m))
    rwa [right_card hq.pos] at h

theorem prod_prime_pos (pr : ∀ q ∈ s, Nat.Prime q) : 0 < ∏ q ∈ s, q :=
  prod_pos fun q h => (pr q h).pos

/-- An elementary support bound for the multiplicity of any attained residue. -/
theorem support_bound (pr : ∀ q ∈ s, Nat.Prime q) (a : ZMod m)
    (ha : a ∈ support m (∏ q ∈ s, q)) :
    2^(s.card+1) ≤ (fiber (∏ q ∈ s, q) a).card * 2^(support m (∏ q ∈ s, q)).card := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp [support] at ha
    subst a
    simp [support,fiber]
    exact ⟨1,by simp⟩
  | @insert q s notin ih =>
    have hq := pr q (mem_insert_self q s)
    have ps : ∀ r ∈ s, Nat.Prime r := fun r hr => pr r (mem_insert_of_mem hr)
    let n := ∏ r ∈ s, r
    have hn : 0 < n := prod_prime_pos ps
    have nd : ¬q ∣ n := by
      intro d
      exact notin (by rw [← Nat.primeFactors_prod ps]; exact Nat.mem_primeFactors.mpr ⟨hq,d,hn.ne'⟩)
    rw [prod_insert notin] at ha
    rw [prod_insert notin,card_insert_of_notMem notin,pow_succ]
    change a ∈ support m (q*n) at ha
    change 2^(s.card+1)*2 ≤ (fiber (q*n) a).card * 2^(support m (q*n)).card
    by_cases same : support m (q*n) = support m n
    · rw [same] at ha ⊢
      obtain ⟨b,hb,eq⟩ := stable_preimage hn hq nd same ha
      have h := Nat.add_le_add (ih ps a ha) (ih ps b hb)
      rw [← add_mul,← mul_two] at h
      exact h.trans (Nat.mul_le_mul_right _ (stable_count hn hq nd eq))
    · have inc : (support m n).card < (support m (q*n)).card :=
        card_lt_card ⟨support_grows hn hq.pos,fun rev =>
          same (Subset.antisymm rev (support_grows hn hq.pos))⟩
      obtain ⟨b,hb,le⟩ := growth_count hn hq ha
      calc
        _ ≤ (fiber n b).card * 2^(support m n).card * 2 :=
          Nat.mul_le_mul_right _ (ih ps b hb)
        _ = (fiber n b).card * 2^((support m n).card+1) := by rw [pow_succ,mul_assoc]
        _ ≤ _ := Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) inc)

/-- At least 2^(t+1-m) subproducts of t different primes give 1 modulo m.
Truncated subtraction makes the bound at least one even for small t. -/
theorem subproducts_one (hm : 0 < m) (pr : ∀ q ∈ s, Nat.Prime q) :
    2^(s.card+1-m) ≤ (fiber (∏ q ∈ s, q) (1 : ZMod m)).card := by
  let n := ∏ q ∈ s, q
  have hn : 0 < n := prod_prime_pos pr
  have h : (1 : ZMod m) ∈ support m n :=
    (mem_support hn).mpr ⟨1,one_dvd _,Nat.cast_one⟩
  by_cases small : s.card+1 ≤ m
  · rw [Nat.sub_eq_zero_of_le small,pow_zero]
    exact card_pos.mpr ⟨1,(mem_fiber hn).mpr ⟨one_dvd _,Nat.cast_one⟩⟩
  have : NeZero m := ⟨hm.ne'⟩
  have b := (support m n).card_le_univ
  rw [ZMod.card] at b
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^m)
  rw [← pow_add,Nat.sub_add_cancel (by omega)]
  exact (support_bound pr _ h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) b))

end ErdosStraus.Powers
