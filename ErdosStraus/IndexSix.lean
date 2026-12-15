module

public import ErdosStraus.CyclicBlock
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic

/-! An exact two-set criterion when the powers of 2 have index six.
The exponent h is odd, so negation changes the sign of the h-th power. -/
public section
namespace ErdosStraus
open Finset

/-- The three cube roots of 1 among the six classes. -/
@[expose] def CubeClass {q : ℕ} (z : ZMod q) : Prop := z^3 = 1

/-- The identity and the two primitive sixth roots. -/
@[expose] def NarrowClass {q : ℕ} (z : ZMod q) : Prop :=
  z = 1 ∨ (z^3 = -1 ∧ z ≠ -1)

namespace IndexSix
variable {q h : ℕ} [Fact q.Prime]

private theorem diff (hq : 2 < q) : (1 : ZMod q) ≠ -1 := by
  intro e
  have z : ((2 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_two,← one_add_one_eq_two,← eq_neg_iff_add_eq_zero]
    exact e
  exact Nat.not_dvd_of_pos_of_lt (by decide) hq ((ZMod.natCast_eq_zero_iff _ _).mp z)

private theorem disjoint_cubes {u v : ZMod q} (hq : 2 < q)
    (e : u = -v ∨ u*v = -1) (same : u^3 = v^3) (val : v^3 = 1 ∨ v^3 = -1) : False := by
  have odd : Odd 3 := by decide
  rcases e with e | e
  · rw [e,odd.neg_pow] at same
    rcases val with h|h <;> rw [h] at same
    · exact diff hq same.symm
    · rw [neg_neg] at same
      exact diff hq same
  · have eq := congrArg (fun z : ZMod q => z^3) e
    simp only [mul_pow,same,odd.neg_pow,one_pow] at eq
    rcases val with h|h <;> rw [h] at eq <;> simp only [neg_mul_neg,one_mul] at eq <;>
      exact diff hq eq

private theorem escape {u v : ZMod q} (hq : 2 < q) (e : u = -v ∨ u*v = -1) :
    (¬ CubeClass u ∨ ¬ CubeClass v) ∧ (¬ NarrowClass u ∨ ¬ NarrowClass v) := by
  constructor
  · by_contra! both
    exact disjoint_cubes hq e (both.1.trans both.2.symm) (Or.inl both.2)
  · by_contra! both
    obtain ⟨hu,hv⟩ := both
    rcases hu with rfl | ⟨hu,nu⟩ <;> rcases hv with rfl | ⟨hv,nv⟩
    · simp [diff hq] at e
    · apply nv
      rcases e with e|e
      · exact neg_eq_iff_eq_neg.mp e.symm
      · simpa using e
    · exact nu (by simpa using e)
    · exact disjoint_cubes hq e (hu.trans hv.symm) (Or.inr hv)

private theorem sixth {u : ZMod q} (size : q = 6*h+1) (nz : u ≠ 0) :
    (u^h)^3 = 1 ∨ (u^h)^3 = -1 := by
  apply sq_eq_one_iff.mp
  rw [← pow_mul,← pow_mul,show h*(3*2)=q-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one nz

/-- The two nonidentity cube roots pair with either primitive sixth root
by sum or product. Factoring the two cubics avoids choosing a generator. -/
private theorem mixed {u v : ZMod q} (a : u^3 = -1) (b : v^3 = 1)
    (nu : u ≠ -1) (nv : v ≠ 1) : u = -v ∨ u*v = -1 := by
  have f : u^2-u+1 = 0 := by
    have e : (u+1)*(u^2-u+1) = 0 := by
      rw [show (u+1)*(u^2-u+1)=u^3+1 by ring,a,neg_add_cancel]
    exact (mul_eq_zero.mp e).resolve_left (mt eq_neg_iff_add_eq_zero.mpr nu)
  have g : v^2+v+1 = 0 := by
    have e : (v-1)*(v^2+v+1) = 0 := by
      rw [show (v-1)*(v^2+v+1)=v^3-1 by ring,b,sub_self]
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr nv)
  rw [eq_neg_iff_add_eq_zero,eq_neg_iff_add_eq_zero,← mul_eq_zero]
  rw [show (u+v)*(u*v+1)=v*(u^2-u+1)+u*(v^2+v+1) by ring,f,g,mul_zero,mul_zero,add_zero]

private theorem lift_opposite {p m a u v : ℕ} (hp : p.Prime) (hq : 2 < q) (lt : q < p)
    (eq : 4*(2^a*m) = p+q) (ord : IsPrimitiveRoot (2 : ZMod q) h) (odd : Odd h)
    (short : h ≤ 2*a+1) (hu : u ∣ p*m) (hv : v ∣ p*m) (nz : (u : ZMod q) ≠ 0)
    (op : (u : ZMod q)^h = -(v : ZMod q)^h) : Slice p (2^a*m) := by
  have pos : 0 < h := odd.pos
  let _ : NeZero h := ⟨pos.ne'⟩
  have root : (-(v : ZMod q) / u)^h = 1 := by
    rw [div_pow,odd.neg_pow,← op,div_self (pow_ne_zero _ nz)]
  obtain ⟨i,hi,e⟩ := ord.eq_pow_of_pow_eq_one root
  have hm : 0 < p*m := Nat.mul_pos hp.pos (by
    by_contra! le
    rw [show m=0 by omega,mul_zero,mul_zero] at eq
    omega)
  apply (slice_iff_short_cycle (r := 2) (a := a) (m := p*m) hp hq lt eq
    Nat.prime_two (by ring) pos (by simpa using ord.pow_eq_one) short).mpr
  refine ⟨u,⟨u,mem_inter.mpr ⟨mem_image.mpr ⟨u,Nat.mem_divisors.mpr ⟨hu,hm.ne'⟩,
    one_mul _⟩,mem_image.mpr ⟨0,mem_range.mpr pos,by simp⟩⟩⟩,
    ⟨-(v : ZMod q),mem_inter.mpr ⟨mem_image.mpr ⟨v,Nat.mem_divisors.mpr ⟨hv,hm.ne'⟩,
    neg_one_mul _⟩,mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩⟩⟩⟩
  simpa [mul_comm] using ((div_eq_iff nz).mp e.symm).symm

private theorem strip {a m u : ℕ} (ord : IsPrimitiveRoot (2 : ZMod q) h)
    (dv : u ∣ 2^a*m) : ∃ r, r ∣ m ∧ (u : ZMod q)^h = (r : ZMod q)^h := by
  obtain ⟨b,r,hb,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  refine ⟨r,hr,?_⟩
  rw [Nat.cast_mul,mul_pow,Nat.cast_pow,Nat.cast_two,← pow_mul,mul_comm i,pow_mul,
    ord.pow_eq_one,one_pow,one_mul]

private theorem four (ord : IsPrimitiveRoot (2 : ZMod q) h) : (4 : ZMod q)^h = 1 := by
  rw [show (4 : ZMod q) = 2*2 by norm_num,mul_pow,ord.pow_eq_one,one_mul]

private theorem project {u v : ℕ} (ord : IsPrimitiveRoot (2 : ZMod q) h) (odd : Odd h)
    (hit : q ∣ u+v ∨ q ∣ 1+4*u*v) :
    (u : ZMod q)^h = -(v : ZMod q)^h ∨ (u : ZMod q)^h * (v : ZMod q)^h = -1 := by
  rcases hit with sum | product
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,← eq_neg_iff_add_eq_zero] at sum
    exact Or.inl (by rw [sum,odd.neg_pow])
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_ofNat,add_comm,← eq_neg_iff_add_eq_zero] at product
    have e := congrArg (fun z : ZMod q => z^h) product
    simp only [mul_pow,four ord,one_mul,odd.neg_pow,one_pow] at e
    exact Or.inr e

end IndexSix

open IndexSix in
/-- Suppose the powers of 2 have index six and odd order h modulo a prime q.
If x contains at least (h−1)/2 factors of 2, there are just two ways for
the slice to fail. The test only uses the divisors of the remaining m. -/
theorem index_six_iff {p q m a h : ℕ} [Fact q.Prime] (hp : p.Prime)
    (lt : q < p) (eq : 4*(2^a*m) = p+q) (size : q = 6*h+1)
    (ord : IsPrimitiveRoot (2 : ZMod q) h) (odd : Odd h) (short : h ≤ 2*a+1) :
    Slice p (2^a*m) ↔ (∃ r, r ∣ m ∧ ¬CubeClass ((r : ZMod q)^h)) ∧
      (∃ s, s ∣ m ∧ ¬NarrowClass ((s : ZMod q)^h)) := by
  have hq : 2 < q := by have := odd.pos; omega
  constructor
  · intro hit
    obtain ⟨u,v,hu,hv,test⟩ := (slice_iff_two_tests hp hq lt eq).mp hit
    obtain ⟨r,hr,er⟩ := strip ord hu
    obtain ⟨s,hs,es⟩ := strip ord hv
    have w := project ord odd test
    rw [er,es] at w
    obtain ⟨hc,he⟩ := escape hq w
    exact ⟨hc.elim (fun n => ⟨r,hr,n⟩) (fun n => ⟨s,hs,n⟩),
      he.elim (fun n => ⟨r,hr,n⟩) (fun n => ⟨s,hs,n⟩)⟩
  · rintro ⟨⟨r,hr,nq⟩,⟨s,hs,ne⟩⟩
    have nz {u : ℕ} (hu : u ∣ p*m) : (u : ZMod q) ≠ 0 := by
      intro e
      have dv := dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp e)
        (dvd_trans hu (Nat.mul_dvd_mul_left p (dvd_mul_left m (2^a))))
      have co := (shift_coprime hp (by omega) lt eq).gcd_eq_one
      rw [Nat.gcd_eq_left dv] at co
      omega
    have supply {u v : ℕ} (hu : u ∣ p*m) (hv : v ∣ p*m)
        (op : (u : ZMod q)^h = -(v : ZMod q)^h) :=
      lift_opposite hp hq lt eq ord odd short hu hv (nz hu) op
    have dr := Nat.dvd_mul_left_of_dvd hr p
    have ds := Nat.dvd_mul_left_of_dvd hs p
    have a3 := (sixth size (nz dr)).resolve_left nq
    by_cases nr : (r : ZMod q)^h = -1
    · exact supply dr (one_dvd _) (by rw [Nat.cast_one,one_pow,nr])
    by_cases ns : (s : ZMod q)^h = -1
    · exact supply ds (one_dvd _) (by rw [Nat.cast_one,one_pow,ns])
    have b3 := (sixth size (nz ds)).resolve_right (fun e => ne (Or.inr ⟨e,ns⟩))
    rcases mixed a3 b3 nr (fun e => ne (Or.inl e)) with sum|prod
    · exact supply dr ds sum
    · have same : (p : ZMod q)^h = (m : ZMod q)^h := by
        have e := congrArg (fun d : ℕ => (d : ZMod q)^h) eq
        simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
          ZMod.natCast_self,add_zero,mul_pow,four ord,one_mul] at e
        rw [← pow_mul,mul_comm a,pow_mul,ord.pow_eq_one,one_pow,one_mul] at e
        exact e.symm
      obtain ⟨t,ht⟩ := hs
      have dt : t ∣ m := ht.symm ▸ dvd_mul_left _ _
      apply supply (Nat.mul_dvd_mul_left p hr) (Nat.dvd_mul_left_of_dvd dt p)
      rw [Nat.cast_mul,mul_pow,same,ht,Nat.cast_mul,mul_pow,
        mul_comm _ ((r : ZMod q)^h),← mul_assoc,prod,neg_one_mul]

end ErdosStraus
