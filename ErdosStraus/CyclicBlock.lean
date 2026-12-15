module

public import ErdosStraus.Opposite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.Divisors

/-! A repeated factor of px can be used on either side of an opposite pair.
Track divisor residues and their negatives in the same cycle. The multiplier
need not generate -1 and the modulus need not be prime. -/
public section
namespace ErdosStraus
open Finset

/-- One cycle, with h any positive period of multiplication by r. -/
@[expose] def powerCycle {q : ℕ} (r h : ℕ) (c : ZMod q) : Finset (ZMod q) :=
  (range h).image fun i => c * (r : ZMod q)^i

/-- The positions hit by the divisors of m with a chosen sign s. -/
@[expose] def signedPositions {q : ℕ} (r h m : ℕ) (c s : ZMod q) : Finset (ZMod q) :=
  (m.divisors.image fun u : ℕ => s * (u : ZMod q)) ∩ powerCycle r h c

private theorem positions_subset {r h m n q : ℕ} {c s : ZMod q}
    (hn : 0 < n) (div : m ∣ n) : signedPositions r h m c s ⊆ signedPositions r h n c s := by
  intro y hy
  obtain ⟨e,cy⟩ := mem_inter.mp hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp e
  exact mem_inter.mpr ⟨mem_image.mpr ⟨u,Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.mem_divisors.mp hu).1 div,hn.ne'⟩,rfl⟩,cy⟩

private theorem cycle_step {r h q : ℕ} {c y : ZMod q} (period : (r : ZMod q)^h = 1)
    (hy : y ∈ powerCycle r h c) : y * r ∈ powerCycle r h c := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [mul_assoc,← pow_succ]
  by_cases lt : i+1 < h
  · exact mem_image.mpr ⟨i+1,mem_range.mpr lt,rfl⟩
  have := mem_range.mp hi
  exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by rw [show i+1=h by omega,period,pow_zero]⟩

/-- Adding one copy of r must reach a new position unless the cycle is full. -/
private theorem step_growth {q r h m : ℕ} {c s : ZMod q} (period : (r : ZMod q)^h = 1)
    (pos : 0 < r*m) (start : (signedPositions r h m c s).Nonempty)
    (gap : ¬powerCycle r h c ⊆ signedPositions r h (r*m) c s) :
    (signedPositions r h m c s).card < (signedPositions r h (r*m) c s).card := by
  have sub : signedPositions r h m c s ⊆ signedPositions r h (r*m) c s :=
    positions_subset pos (dvd_mul_left _ _)
  by_contra! le
  have eq := eq_of_subset_of_card_le sub le
  have step (y) (hy : y ∈ signedPositions r h m c s) : y*r ∈ signedPositions r h m c s := by
    rw [eq]
    obtain ⟨dv,cy⟩ := mem_inter.mp hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp dv
    exact mem_inter.mpr ⟨mem_image.mpr ⟨r*u,Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left r (Nat.mem_divisors.mp hu).1,pos.ne'⟩,
      by rw [Nat.cast_mul,mul_comm (r : ZMod q),mul_assoc]⟩,cycle_step period cy⟩
  obtain ⟨y,hy⟩ := start
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hy).2
  have run (j : ℕ) : c * (r : ZMod q)^i * r^j ∈ signedPositions r h m c s := by
    induction j with
    | zero => simpa using hy
    | succ j ih => rw [pow_succ,← mul_assoc]; exact step _ ih
  apply gap
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have hit := run (h-i+j)
  rw [mul_assoc,← pow_add,show i+(h-i+j)=h+j by have := mem_range.mp hi; omega,
    pow_add,period,one_mul] at hit
  exact sub hit

private theorem positions_grow {q r h m a : ℕ} {c s : ZMod q} (period : (r : ZMod q)^h = 1)
    (pos : 0 < r^a*m) (start : (signedPositions r h m c s).Nonempty)
    (gap : ¬powerCycle r h c ⊆ signedPositions r h (r^a*m) c s) :
    (signedPositions r h m c s).card + a ≤ (signedPositions r h (r^a*m) c s).card := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc] at pos gap ⊢
    have prev := Nat.pos_of_mul_pos_left pos
    have sub : signedPositions r h (r^a*m) c s ⊆ signedPositions r h (r*(r^a*m)) c s :=
      positions_subset pos (dvd_mul_left _ _)
    have before := ih prev (fun u => gap (u.trans sub))
    have up := step_growth period pos
      (start.mono (positions_subset prev (dvd_mul_left _ _))) gap
    omega

/-- If both signs occur, failure requires enough room for both sets
to grow by at least a positions each within a cycle of length at most h. -/
theorem cycle_capacity {p x q r h m a : ℕ} (hp : p.Prime)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (div : r^a*m ∣ p*x)
    (period : (r : ZMod q)^h = 1) (c : ZMod q)
    (plus : (signedPositions r h m c 1).Nonempty)
    (minus : (signedPositions r h m c (-1)).Nonempty) (miss : ¬Slice p x) :
    (signedPositions r h m c 1).card + (signedPositions r h m c (-1)).card + 2*a ≤ h := by
  have pos := Nat.pos_of_dvd_of_pos div (Nat.mul_pos hp.pos (by omega : 0 < x))
  let A := signedPositions r h (r^a*m) c 1
  let B := signedPositions r h (r^a*m) c (-1)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro y ya yb
    obtain ⟨u,hu,eu⟩ := mem_image.mp (mem_inter.mp ya).1
    obtain ⟨v,hv,ev⟩ := mem_image.mp (mem_inter.mp yb).1
    apply miss
    apply (slice_iff_opposite hp hq lt hs).mpr
    refine ⟨u,v,dvd_trans (Nat.mem_divisors.mp hu).1 div,dvd_trans (Nat.mem_divisors.mp hv).1 div,?_⟩
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,← eq_neg_iff_add_eq_zero]
    simpa using eu.trans ev.symm
  have sa : A ⊆ powerCycle r h c := inter_subset_right
  have sb : B ⊆ powerCycle r h c := inter_subset_right
  obtain ⟨u,hu⟩ := plus.mono (positions_subset pos (dvd_mul_left _ _))
  obtain ⟨v,hv⟩ := minus.mono (positions_subset pos (dvd_mul_left _ _))
  have ga := positions_grow period pos plus (fun sub => disjoint_left.mp dis (sub (sb hv)) hv)
  have gb := positions_grow period pos minus (fun sub => disjoint_left.mp dis hu (sub (sa hu)))
  have size : (A ∪ B).card ≤ (range h).card :=
    (card_le_card (union_subset sa sb)).trans card_image_le
  rw [card_union_of_disjoint dis,card_range] at size
  unfold A B at size
  omega


/-- The count is sufficient for any period, even for a composite multiplier. -/
theorem slice_of_cycle {p x q r h m a : ℕ} (hp : p.Prime)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (div : r^a*m ∣ p*x)
    (period : (r : ZMod q)^h = 1) (c : ZMod q)
    (plus : (signedPositions r h m c 1).Nonempty)
    (minus : (signedPositions r h m c (-1)).Nonempty)
    (large : h < (signedPositions r h m c 1).card + (signedPositions r h m c (-1)).card + 2*a) :
    Slice p x := by
  by_contra miss
  exact (not_lt_of_ge (cycle_capacity hp hq lt hs div period c plus minus miss)) large

private theorem cycle_return {q r h i : ℕ} {c y : ZMod q} (pos : 0 < h)
    (period : (r : ZMod q)^h = 1) (hit : y * r^i = c) : y ∈ powerCycle r h c := by
  have all (j : ℕ) : c * (r : ZMod q)^j ∈ powerCycle r h c := by
    induction j with
    | zero => exact mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩
    | succ j ih => rw [pow_succ,← mul_assoc]; exact cycle_step period ih
  have back := all ((h-1)*i)
  have e : i+(h-1)*i = h*i := by
    calc
      _ = (1+(h-1))*i := by ring
      _ = _ := by rw [show 1+(h-1)=h by omega]
  rw [← hit,mul_assoc,← pow_add,e,pow_mul,period,one_pow,mul_one,hit] at back
  exact back

private theorem factor_position {q r h m a u : ℕ} (hr : r.Prime)
    (pos : 0 < h) (period : (r : ZMod q)^h = 1) (hm : 0 < m)
    (dv : u ∣ r^a*m) (s : ZMod q) :
    (signedPositions r h m (s * (u : ZMod q)) s).Nonempty := by
  obtain ⟨b,t,hb,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hr).mp hb
  refine ⟨s * t,mem_inter.mpr ⟨mem_image.mpr ⟨t,Nat.mem_divisors.mpr ⟨ht,hm.ne'⟩,rfl⟩,?_⟩⟩
  apply cycle_return (i := i) pos period
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm (t : ZMod q)]

/-- Exact reduction for a short period. Strip off r^a from px and test
whether a cycle meets both the divisors of m and their negatives. -/
theorem slice_iff_short_cycle {p x q r h m a : ℕ} (hp : p.Prime)
    (hq : 2 < q) (lt : q < p) (hs : 4*x = p+q) (hr : r.Prime) (split : p*x = r^a*m)
    (pos : 0 < h) (period : (r : ZMod q)^h = 1) (short : h ≤ 2*a+1) :
    Slice p x ↔ ∃ c : ZMod q, (signedPositions r h m c 1).Nonempty ∧
      (signedPositions r h m c (-1)).Nonempty := by
  constructor
  · intro hit
    have prod : 0 < p*x := Nat.mul_pos hp.pos (by omega)
    rw [split] at prod
    have hm := Nat.pos_of_mul_pos_left prod
    obtain ⟨u,v,hu,hv,add⟩ := (slice_iff_opposite hp hq lt hs).mp hit
    rw [split] at hu hv
    have eu := factor_position hr pos period hm hu 1
    have ev := factor_position hr pos period hm hv (-1)
    have eq : (1 : ZMod q) * u = (-1 : ZMod q) * v := by
      rw [one_mul,neg_one_mul,eq_neg_iff_add_eq_zero,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
      exact add
    rw [← eq] at ev
    exact ⟨_,eu,ev⟩
  · rintro ⟨c,plus,minus⟩
    refine slice_of_cycle hp hq lt hs (dvd_of_eq split.symm) period c plus minus ?_
    have := card_pos.mpr plus
    have := card_pos.mpr minus
    omega

end ErdosStraus
