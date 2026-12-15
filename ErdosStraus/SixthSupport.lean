module

public import ErdosStraus.IndexSixFactors
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.FieldTheory.Finite.Basic

/-! Small products of sixth roots control the possible multiplicities of the
nonidentity prime images.  The application needs only enough powers of 2
to detect a *single* divisor with image −1. -/
public section
namespace ErdosStraus
namespace SixthSupport

open Multiset
variable {q : ℕ} [Fact q.Prime]

/-- The two primitive sixth roots multiply to 1. -/
private theorem alternatives {u v : ZMod q} (hu : u^3 = -1) (hv : v^3 = -1)
    (nu : u ≠ -1) (nv : v ≠ -1) : v = u ∨ v = u⁻¹ := by
  have quad {x : ZMod q} (hx : x^3 = -1) (nx : x ≠ -1) : x^2-x+1 = 0 := by
    have e : (x+1)*(x^2-x+1) = 0 := by
      rw [show (x+1)*(x^2-x+1)=x^3+1 by ring,hx,neg_add_cancel]
    exact (mul_eq_zero.mp e).resolve_left (mt eq_neg_iff_add_eq_zero.mpr nx)
  by_cases same : v = u
  · exact Or.inl same
  have e : (v-u)*(v*u-1) = 0 := by
    rw [show (v-u)*(v*u-1)=u*(v^2-v+1)-v*(u^2-u+1) by ring,
      quad hv nv,quad hu nu,mul_zero,mul_zero,sub_self]
  exact Or.inr (inv_eq_of_mul_eq_one_left
    (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr same)))).symm

/-- With a primitive sixth root w present, avoiding −1 on submultisets
of size at most three leaves just two possible multiplicity profiles. -/
theorem profiles (ne : (1 : ZMod q) ≠ -1) {s : Multiset (ZMod q)} {w : ZMod q}
    (roots : ∀ z ∈ s, z ≠ 1 ∧ (z^3 = 1 ∨ z^3 = -1))
    (avoid : ∀ t : Multiset (ZMod q), t ≤ s → t.card ≤ 3 → t.prod ≠ -1)
    (hw : w ∈ s) (neg : w^3 = -1) :
    s ≤ w ::ₘ w ::ₘ w⁻¹ ::ₘ w⁻¹ ::ₘ 0 ∨ s ≤ w ::ₘ w ::ₘ (-w) ::ₘ 0 := by
  have nw : w ≠ 0 := by
    intro eq
    simp [eq] at neg
  have single {z : ZMod q} (hz : z ∈ s) : z ≠ -1 := by
    simpa using avoid {z} (singleton_le.mpr hz) (by simp)
  have pair {z v : ZMod q} (hz : z ∈ s) (hv : v ∈ s) (ne : z ≠ v) : z*v ≠ -1 := by
    have sub : z ::ₘ v ::ₘ 0 ≤ s :=
      (cons_le_of_notMem (by simp [ne])).mpr ⟨hz,by simpa using hv⟩
    simpa using avoid _ sub (by simp)
  have twice {z : ZMod q} (hz : z^3 = -1) : s.count z ≤ 2 := by
    by_contra! bad
    have sub := le_count_iff_replicate_le.mp (show 3 ≤ s.count z by omega)
    exact avoid _ sub (by simp) (by rw [prod_replicate,hz])
  have negInv : (w⁻¹)^3 = -1 := by rw [inv_pow,neg,inv_neg,inv_one]
  have diff {z : ZMod q} (hz : z^3 = 1) : z ≠ w ∧ z ≠ w⁻¹ := by
    exact ⟨fun e => ne (hz.symm.trans (e ▸ neg)),fun e => ne (hz.symm.trans (e ▸ negInv))⟩
  have kinds {z : ZMod q} (hz : z ∈ s) : z = w ∨ z = w⁻¹ ∨ z = -w := by
    obtain ⟨one,h⟩ := roots z hz
    rcases h with h|h
    · have e : (-z)^3 = -1 := by rw [show (-z)^3 = -(z^3) by ring,h]
      rcases alternatives neg e (single hw) (fun bad => one (neg_inj.mp bad)) with eq|eq
      · exact Or.inr (Or.inr (neg_eq_iff_eq_neg.mp eq))
      · exfalso
        apply pair hz hw (diff h).1
        rw [neg_eq_iff_eq_neg.mp eq,neg_mul,inv_mul_cancel₀ nw]
    · exact (alternatives neg h (single hw) (single hz)).imp_right Or.inl
  by_cases other : -w ∈ s
  · right
    have cube : (-w)^3 = 1 := by rw [show (-w)^3 = -(w^3) by ring,neg,neg_neg]
    have banned : w⁻¹ ∉ s := by
      intro inv
      exact pair other inv (diff cube).2 (by rw [neg_mul,mul_inv_cancel₀ nw])
    have once : s.count (-w) ≤ 1 := by
      by_contra! bad
      have sub := le_count_iff_replicate_le.mp (show 2 ≤ s.count (-w) by omega)
      have hs : w ::ₘ replicate 2 (-w) ≤ s :=
        (cons_le_of_notMem (fun eq => (diff cube).1 (eq_of_mem_replicate eq).symm)).mpr ⟨hw,sub⟩
      exact avoid _ hs (by simp) (by rw [prod_cons,prod_replicate]; convert neg using 1; ring)
    refine le_iff_count.mpr fun z => ?_
    by_cases hz : z ∈ s
    · rcases kinds hz with rfl|rfl|rfl
      · simp only [count_cons_self]; have := twice neg; omega
      · exact (banned hz).elim
      · simp only [count_cons,count_zero]; split_ifs <;> omega
    · rw [count_eq_zero_of_notMem hz]; exact Nat.zero_le _
  · left
    refine le_iff_count.mpr fun z => ?_
    by_cases hz : z ∈ s
    · rcases kinds hz with rfl|rfl|rfl
      · simp only [count_cons_self]; have := twice neg; omega
      · simp only [count_cons,count_zero]; have := twice negInv; split_ifs <;> omega
      · exact (other hz).elim
    · rw [count_eq_zero_of_notMem hz]; exact Nat.zero_le _

omit [Fact q.Prime] in
/-- The only way to attain the bound of four is to use both primitive
sixth roots twice each. -/
theorem size {s : Multiset (ZMod q)} {w : ZMod q}
    (profile : s ≤ w ::ₘ w ::ₘ w⁻¹ ::ₘ w⁻¹ ::ₘ 0 ∨ s ≤ w ::ₘ w ::ₘ (-w) ::ₘ 0) :
    s.card ≤ 4 ∧ (s.card = 4 ↔ s = w ::ₘ w ::ₘ w⁻¹ ::ₘ w⁻¹ ::ₘ 0) := by
  have sub : s.card ≤ 4 ∧ (s.card = 4 → s = w ::ₘ w ::ₘ w⁻¹ ::ₘ w⁻¹ ::ₘ 0) := by
    rcases profile with p|p
    · exact ⟨by simpa using card_le_card p, fun e => eq_of_le_of_card_le p (by simp [e])⟩
    · have small : s.card ≤ 3 := by simpa using card_le_card p
      exact ⟨by omega,fun e => by omega⟩
  exact ⟨sub.1,sub.2,fun e => by rw [e]; simp⟩

variable {p h a m : ℕ}

/-- Multiplying a divisor by available powers of 2 covers the exponent
intervals [−a,a] and [−2a−2,−2] in the two tests, respectively. -/
theorem slice_of_neg_image (hp : p.Prime) (hq : 2 < q) (lt : q < p)
    (eq : 4*(2^a*m) = p+q) (ord : IsPrimitiveRoot (2 : ZMod q) h)
    (odd : Odd h) (ha : 1 ≤ a) (cover : h ≤ 3*(a+1)) {d : ℕ} (hd : d ∣ m)
    (image : (d : ZMod q)^h = -1) : Slice p (2^a*m) := by
  let _ : NeZero h := ⟨odd.pos.ne'⟩
  have root : (-(d : ZMod q))^h = 1 := by rw [odd.neg_pow,image,neg_neg]
  obtain ⟨i,hi,e⟩ := ord.eq_pow_of_pow_eq_one root
  have power {j : ℕ} (hj : j ≤ a) : 2^j ∣ 2^a := pow_dvd_pow _ hj
  apply (slice_iff_two_tests hp hq lt eq).mpr
  by_cases lo : i ≤ a
  · refine ⟨2^i,d,dvd_trans (power lo) (dvd_mul_right _ _),
      dvd_trans hd (dvd_mul_left _ _),Or.inl ?_⟩
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_two,
      ← eq_neg_iff_add_eq_zero]
    exact e
  have rem : (2 : ZMod q)^(h-i) * d = -1 := by
    rw [← neg_eq_iff_eq_neg,← mul_neg,← e,← pow_add,Nat.sub_add_cancel hi.le,
      ord.pow_eq_one]
  by_cases high : h-i ≤ a
  · refine ⟨2^(h-i)*d,1,Nat.mul_dvd_mul (power high) hd,one_dvd _,Or.inl ?_⟩
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,
      Nat.cast_one,rem,neg_add_cancel]
  obtain ⟨j,k,hj,hk,total⟩ : ∃ j k : ℕ, j ≤ a ∧ k ≤ a ∧ 2+j+k = h-i :=
    ⟨min a (h-i-2),h-i-2-a,by omega,by omega,by omega⟩
  refine ⟨2^j,2^k*d,dvd_trans (power hj) (dvd_mul_right _ _),
    Nat.mul_dvd_mul (power hk) hd,Or.inr ?_⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_two,Nat.cast_ofNat,
    show (4 : ZMod q) = 2^2 by norm_num,← mul_assoc,← pow_add,← pow_add,total,rem,
    add_neg_cancel]

/-- Images of the prime factors of m, with multiplicities retained and
the identity deleted. -/
@[expose] def primeImages (q h m : ℕ) : Multiset (ZMod q) :=
  ((m.primeFactorsList : Multiset ℕ).map (fun d : ℕ => (d : ZMod q)^h)).filter (· ≠ 1)

private theorem subproduct {s : Multiset ℕ} {t : Multiset (ZMod q)}
    (sub : t ≤ s.map (fun d : ℕ => (d : ZMod q)^h)) :
    ∃ d : ℕ, d ∣ s.prod ∧ t.prod = (d : ZMod q)^h := by
  induction t using Multiset.induction_on generalizing s with
  | empty => exact ⟨1,one_dvd _,by simp⟩
  | cons z t ih =>
    obtain ⟨r,hr,rfl⟩ := mem_map.mp (mem_of_le sub (mem_cons_self _ _))
    have tail : t ≤ (s.erase r).map (fun d : ℕ => (d : ZMod q)^h) := by
      apply (cons_le_cons_iff ((r : ZMod q)^h)).mp
      rw [← map_cons (fun d : ℕ => (d : ZMod q)^h) r (s.erase r),cons_erase hr]
      exact sub
    obtain ⟨d,dv,pr⟩ := ih tail
    exact ⟨r*d,by rw [← prod_erase hr]; exact Nat.mul_dvd_mul_left _ dv,
      by rw [prod_cons,pr,Nat.cast_mul,mul_pow]⟩

/-- If a noncube prime image occurs, a failed slice forces a submultiset
of one of two lists.  The bound applies already at h ≤ 3(a+1). -/
theorem prime_profiles (hp : p.Prime) (lt : q < p)
    (eq : 4*(2^a*m) = p+q) (size : q = 6*h+1) (ord : IsPrimitiveRoot (2 : ZMod q) h)
    (odd : Odd h) (ha : 1 ≤ a) (cover : h ≤ 3*(a+1))
    (miss : ¬Slice p (2^a*m)) (noncube : ¬CubePrimes q h m) :
    ∃ w ∈ primeImages q h m, w^3 = -1 ∧ w ≠ -1 ∧
      (primeImages q h m ≤ w ::ₘ w ::ₘ w⁻¹ ::ₘ w⁻¹ ::ₘ 0 ∨
       primeImages q h m ≤ w ::ₘ w ::ₘ (-w) ::ₘ 0) := by
  have hq : 2 < q := by have := odd.pos; omega
  have ne : (1 : ZMod q) ≠ -1 := by
    intro e
    have z : ((2 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_two,← one_add_one_eq_two,← eq_neg_iff_add_eq_zero]
      exact e
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have hm : m ≠ 0 := by
    rintro rfl
    simp at eq
    omega
  have roots : ∀ z ∈ primeImages q h m, z ≠ 1 ∧ (z^3 = 1 ∨ z^3 = -1) := by
    intro z hz
    obtain ⟨mem,nz⟩ := mem_filter.mp hz
    obtain ⟨r,hr,rfl⟩ := mem_map.mp mem
    have unit : (r : ZMod q) ≠ 0 := by
      intro e
      have dv := dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp e)
        (dvd_trans (Nat.dvd_of_mem_primeFactorsList (mem_coe.mp hr))
          (dvd_trans (dvd_mul_left m (2^a)) (dvd_mul_left _ p)))
      have cop := (shift_coprime hp (by omega) lt eq).gcd_eq_one
      rw [Nat.gcd_eq_left dv] at cop
      omega
    refine ⟨nz,sq_eq_one_iff.mp ?_⟩
    rw [← pow_mul,← pow_mul,show h*(3*2)=q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one unit
  have avoid : ∀ t : Multiset (ZMod q), t ≤ primeImages q h m → t.card ≤ 3 → t.prod ≠ -1 := by
    intro t ht _ hit
    obtain ⟨d,hd,pr⟩ := subproduct (le_trans ht (filter_le _ _))
    rw [prod_coe,Nat.prod_primeFactorsList hm] at hd
    exact miss (slice_of_neg_image hp hq lt eq ord odd ha cover hd (pr.symm.trans hit))
  unfold CubePrimes CubeClass at noncube
  push Not at noncube
  obtain ⟨r,hr,dr,nr⟩ := noncube
  have mem : (r : ZMod q)^h ∈ primeImages q h m := by
    apply mem_filter.mpr
    exact ⟨mem_map.mpr ⟨r,mem_coe.mpr ((Nat.mem_primeFactorsList hm).mpr ⟨hr,dr⟩),rfl⟩,
      fun e => nr (by rw [e,one_pow])⟩
  have neg := ((roots _ mem).2).resolve_left nr
  exact ⟨_,mem,neg,by simpa using avoid _ (singleton_le.mpr mem) (by simp),
    profiles ne roots avoid mem neg⟩

/-- Five nonidentity prime images, including at least one outside the
cube roots, suffice even when the powers of 2 do not fill a half-cycle. -/
theorem slice_of_five (hp : p.Prime) (lt : q < p)
    (eq : 4*(2^a*m) = p+q) (sz : q = 6*h+1) (ord : IsPrimitiveRoot (2 : ZMod q) h)
    (odd : Odd h) (ha : 1 ≤ a) (cover : h ≤ 3*(a+1))
    (noncube : ¬CubePrimes q h m) (many : 5 ≤ (primeImages q h m).card) :
    Slice p (2^a*m) := by
  by_contra miss
  obtain ⟨_,_,_,_,profile⟩ := prime_profiles hp lt eq sz ord odd ha cover miss noncube
  exact (Nat.not_succ_le_self 4) (many.trans (size profile).1)

end SixthSupport
end ErdosStraus
