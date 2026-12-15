module

public import ErdosStraus.Opposite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.Divisors

/-! A criterion at a single first denominator, using multiplication by p
on residues modulo q. It only needs p^d = -1 modulo q. -/
public section
namespace ErdosStraus
open Finset

/-- Up to 2d successive residues starting at c, with multiplier p. -/
@[expose] def residueOrbit (p q d : ℕ) (c : ZMod q) : Finset (ZMod q) :=
  (range (2*d)).image fun i => c * (p : ZMod q)^i

/-- Distinct residues of divisors of x in this orbit. -/
@[expose] def orbitDivisors (p q d x : ℕ) (c : ZMod q) : Finset (ZMod q) :=
  (x.divisors.image fun u : ℕ => (u : ZMod q)) ∩ residueOrbit p q d c

private theorem orbit_step {p q d : ℕ} {c r : ZMod q}
    (half : (p : ZMod q)^d = -1) (mem : r ∈ residueOrbit p q d c) :
    r * p ∈ residueOrbit p q d c := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  rw [mul_assoc, ← pow_succ]
  by_cases h : i+1 < 2*d
  · exact mem_image.mpr ⟨i+1,mem_range.mpr h,rfl⟩
  have lt := mem_range.mp hi
  have cyc : (p : ZMod q)^(2*d) = 1 := by rw [mul_comm,pow_mul,half]; norm_num
  refine mem_image.mpr ⟨0,mem_range.mpr (by omega),?_⟩
  rw [show i+1 = 2*d by omega,cyc,pow_zero]

private theorem pow_of_closed {p q : ℕ} {S : Finset (ZMod q)}
    (step : ∀ r ∈ S, r * p ∈ S) {r : ZMod q} (hr : r ∈ S) (i : ℕ) :
    r * (p : ZMod q)^i ∈ S := by
  induction i with
  | zero => simpa using hr
  | succ i ih => rw [pow_succ, ← mul_assoc]; exact step _ ih

private theorem neg_of_closed {p q d : ℕ} {S : Finset (ZMod q)}
    (half : (p : ZMod q)^d = -1) (step : ∀ r ∈ S, r * p ∈ S) :
    ∀ r ∈ S, -r ∈ S := by
  intro r hr
  simpa [half] using pow_of_closed step hr d

private theorem orbit_bound {p q d x : ℕ} {c : ZMod q} (hp : p.Prime)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (half : (p : ZMod q)^d = -1)
    (miss : ¬ Slice p x) (D : Finset (ZMod q)) (sub : D ⊆ orbitDivisors p q d x c) :
    let E := D ∪ D.image (· * (p : ZMod q))
    Disjoint E (E.image Neg.neg) ∧ E.card ≤ d := by
  let E := D ∪ D.image (· * (p : ZMod q))
  have base (r : ZMod q) (hr : r ∈ D) : (∃ u, u ∣ x ∧ (u : ZMod q) = r) ∧
      r ∈ residueOrbit p q d c := by
    obtain ⟨hu,ho⟩ := mem_inter.mp (sub hr)
    obtain ⟨u,dv,e⟩ := mem_image.mp hu
    exact ⟨⟨u,(Nat.mem_divisors.mp dv).1,e⟩,ho⟩
  have both (r : ZMod q) (hr : r ∈ E) : (∃ u, u ∣ p*x ∧ (u : ZMod q) = r) ∧
      r ∈ residueOrbit p q d c := by
    rcases mem_union.mp hr with a | b
    · obtain ⟨⟨u,h,e⟩,m⟩ := base r a
      exact ⟨⟨u,dvd_mul_of_dvd_right h p,e⟩,m⟩
    · obtain ⟨s,hsm,rfl⟩ := mem_image.mp b
      obtain ⟨⟨u,h,e⟩,m⟩ := base s hsm
      exact ⟨⟨p*u,Nat.mul_dvd_mul_left p h,by rw [Nat.cast_mul,e,mul_comm]⟩,orbit_step half m⟩
  have dis : Disjoint E (E.image Neg.neg) := by
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hr'
    obtain ⟨u,hu,eu⟩ := (both _ hr).1
    obtain ⟨v,hv,ev⟩ := (both _ hs').1
    apply miss
    apply (slice_iff_opposite hp hq lt hs).mpr
    refine ⟨u,v,hu,hv,?_⟩
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,eu,ev,neg_add_cancel]
  have inc : E ∪ E.image Neg.neg ⊆ residueOrbit p q d c := by
    intro r hr
    rcases mem_union.mp hr with h | h
    · exact (both _ h).2
    obtain ⟨s,h',rfl⟩ := mem_image.mp h
    exact neg_of_closed half (fun _ => orbit_step half) _ (both _ h').2
  have count := (card_le_card inc).trans card_image_le
  rw [card_union_eq_card_add_card.mpr dis,card_image_of_injective _ neg_injective,card_range] at count
  exact ⟨dis,by change E.card ≤ d; omega⟩

/-- With no solution at x, the occupied positions and the additional
positions reached by one multiplication by p together use at most d slots. -/
theorem orbit_runs_bound {p q d x : ℕ} (hp : p.Prime)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (half : (p : ZMod q)^d = -1)
    (miss : ¬ Slice p x) (c : ZMod q) :
    let D := orbitDivisors p q d x c
    D.card + (D.image (· * (p : ZMod q)) \ D).card ≤ d := by
  let D := orbitDivisors p q d x c
  change D.card + (D.image (· * (p : ZMod q)) \ D).card ≤ d
  rw [add_comm,card_sdiff_add_card,union_comm]
  exact (orbit_bound hp hq lt hs half miss D (c := c) (Subset.refl _)).2

/-- Even d distinct divisor residues in a single orbit force a solution.
Neither primality of q nor minimality of the half-period d is required. -/
theorem slice_of_orbit {p q d x : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (half : (p : ZMod q)^d = -1)
    (c : ZMod q) (many : d ≤ (orbitDivisors p q d x c).card) : Slice p x := by
  by_contra miss
  let D := orbitDivisors p q d x c
  let E := D ∪ D.image (· * (p : ZMod q))
  have facts := orbit_bound hp hq lt hs half miss D (c := c) (Subset.refl _)
  have sub : D ⊆ E := subset_union_left
  have eq : D = E := eq_of_subset_of_card_le sub (facts.2.trans many)
  obtain ⟨r,hr⟩ := card_pos.mp (lt_of_lt_of_le hd many)
  have step : ∀ s ∈ D, s * p ∈ D := by
    intro s h
    rw [eq]
    exact mem_union_right _ (mem_image_of_mem _ h)
  exact disjoint_left.mp facts.1 (sub (neg_of_closed half step r hr))
    (mem_image_of_mem _ (sub hr))

private theorem solvable_of_positive_slice {p x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hit : Slice p x) : Solvable p := by
  obtain ⟨y,z,xy,yz,eq⟩ := hit
  exact ⟨x,y,z,hx,hx.trans xy,hx.trans (xy.trans yz),
    (fractions_iff hp.pos hx (hx.trans xy) (hx.trans (xy.trans yz))).mp eq⟩

theorem solvable_of_orbit {p q d x : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (half : (p : ZMod q)^d = -1)
    (c : ZMod q) (many : d ≤ (orbitDivisors p q d x c).card) : Solvable p :=
  solvable_of_positive_slice hp (by omega : 0 < x) (slice_of_orbit hp hd hq lt hs half c many)

/-- The residue is in the orbit of 1 and some power of it is -1. -/
@[expose] def OrbitFactor (p q r : ℕ) : Prop :=
  (∃ i : ℕ, (r : ZMod q) = (p : ZMod q)^i) ∧ (∃ j : ℕ, (r : ZMod q)^j = -1)

private theorem orbit_one {p q d a : ℕ} (hd : 0 < d) (ha : 0 < a) :
    (1 : ZMod q) ∈ orbitDivisors p q d a 1 := by
  refine mem_inter.mpr ⟨mem_image.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,ha.ne'⟩,by simp⟩,?_⟩
  exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩

private theorem orbit_mono {p q d a b : ℕ} {c : ZMod q} (hb : 0 < b) (ab : a ∣ b) :
    orbitDivisors p q d a c ⊆ orbitDivisors p q d b c := by
  intro r h
  obtain ⟨dv,ho⟩ := mem_inter.mp h
  obtain ⟨u,hu,e⟩ := mem_image.mp dv
  exact mem_inter.mpr ⟨mem_image.mpr ⟨u,Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.mem_divisors.mp hu).1 ab,hb.ne'⟩,e⟩,ho⟩

/-- If the slice fails, adjoining such a factor strictly increases the
number of divisor residues in the orbit of 1. Otherwise the old set is
closed under that factor and hence under negation. -/
private theorem orbit_growth {p q d x a r : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (half : (p : ZMod q)^d = -1)
    (miss : ¬ Slice p x) (dvd : r*a ∣ x) (good : OrbitFactor p q r) :
    (orbitDivisors p q d a 1).card < (orbitDivisors p q d (r*a) 1).card := by
  have hx : 0 < x := by omega
  have pos := Nat.pos_of_dvd_of_pos dvd hx
  let D := orbitDivisors p q d a 1
  have inc : D ⊆ orbitDivisors p q d (r*a) 1 := orbit_mono pos (dvd_mul_left a r)
  by_contra! rev
  have eq := eq_of_subset_of_card_le inc rev
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := good
  have step : ∀ s ∈ D, s * r ∈ D := by
    intro s h
    obtain ⟨dv,ho⟩ := mem_inter.mp h
    obtain ⟨u,hu,eu⟩ := mem_image.mp dv
    rw [eq]
    refine mem_inter.mpr ⟨mem_image.mpr ⟨r*u,Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left r (Nat.mem_divisors.mp hu).1,pos.ne'⟩,?_⟩,?_⟩
    · rw [Nat.cast_mul,eu,mul_comm]
    · rw [hi]
      exact pow_of_closed (fun _ => orbit_step half) ho i
  have one : (1 : ZMod q) ∈ D := orbit_one hd (Nat.pos_of_mul_pos_left pos)
  have neg := neg_of_closed hj step 1 one
  have dis := (orbit_bound hp hq lt hs half miss D (inc.trans (orbit_mono hx dvd))).1
  exact disjoint_left.mp dis (mem_union_left _ neg) (mem_image_of_mem _ (mem_union_left _ one))

/-- A list of d-1 factors is enough, counting repetitions. The product
must divide x. No primality or pairwise coprimality of the factors is needed. -/
theorem slice_of_orbit_factors {p q d x : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (half : (p : ZMod q)^d = -1)
    (factors : List ℕ) (dvd : factors.prod ∣ x) (good : ∀ r ∈ factors, OrbitFactor p q r)
    (many : d ≤ factors.length + 1) : Slice p x := by
  by_contra miss
  have hx : 0 < x := by omega
  have growth (l : List ℕ) (div : l.prod ∣ x) (ok : ∀ r ∈ l, OrbitFactor p q r) :
      l.length + 1 ≤ (orbitDivisors p q d l.prod 1).card := by
    induction l with
    | nil => exact card_pos.mpr ⟨1,orbit_one hd (Nat.pos_of_dvd_of_pos div hx)⟩
    | cons r l ih =>
      rw [List.prod_cons] at div
      have prev := ih (dvd_trans (dvd_mul_left _ _) div)
        (fun u h => ok u (List.mem_cons_of_mem _ h))
      have grow := orbit_growth hp hd hq lt hs half miss div (ok r (by simp))
      rw [List.length_cons,List.prod_cons]
      omega
  exact miss (slice_of_orbit hp hd hq lt hs half 1
    (many.trans ((growth factors dvd good).trans (card_le_card (orbit_mono hx dvd)))))

theorem solvable_of_orbit_factors {p q d x : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (half : (p : ZMod q)^d = -1)
    (factors : List ℕ) (dvd : factors.prod ∣ x) (good : ∀ r ∈ factors, OrbitFactor p q r)
    (many : d ≤ factors.length + 1) : Solvable p :=
  solvable_of_positive_slice hp (by omega : 0 < x)
    (slice_of_orbit_factors hp hd hq lt hs half factors dvd good many)

/-- The threshold is sharp at q = 11. At q = 23 the same prime
has enough occupied residues to force an ordered triple. -/
theorem orbit_threshold_1201 :
    ((1201 : ZMod 11)^5 = -1 ∧ (orbitDivisors 1201 11 5 303 1).card = 4 ∧ ¬ Slice 1201 303) ∧
    ((1201 : ZMod 23)^11 = -1 ∧ (orbitDivisors 1201 23 11 306 1).card = 12 ∧ Slice 1201 306) := by
  have half : ((1201 : ℕ) : ZMod 23)^11 = -1 := by decide +kernel
  have count : (orbitDivisors 1201 23 11 306 1).card = 12 := by decide +kernel
  refine ⟨⟨by decide +kernel,by decide +kernel,?_⟩,by decide +kernel,count,?_⟩
  · rintro ⟨y,z,hy,hz,h⟩
    exact no_shift_eleven_1201 (by omega) (by omega) h
  · exact slice_of_orbit (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide) half 1 (by omega)

end ErdosStraus
