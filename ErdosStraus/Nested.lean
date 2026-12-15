module

public import ErdosStraus.CoordinateSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
One test with a single divisor. For a positive integer n, look for g ≥ 1
such that the least positive residue k of −n modulo 4g divides 4g+1.
A success gives the triple (ga, gac, ngc), whose first denominator
divides the second. For an odd prime p the converse holds. These are
exactly the triples x, xc, z in which p does not divide xc.

An exhaustive kernel computation checks the test for every odd prime
below the bound in `below`. This is evidence for a stronger statement
than the original problem. It proves nothing beyond that bound.
-/
public section
namespace ErdosStraus.Nested
open Coordinate

variable {n p g k a h c x Z : ℕ}

/-- Some divisor k of 4g+1 is the negative of n modulo 4g. -/
@[expose] def Test (n : ℕ) : Prop := ∃ g k, 0 < g ∧ k ∣ 4*g+1 ∧ 4*g ∣ n+k

/-- The parameters of the triple built from a successful test. -/
structure Data (n g k a h c : ℕ) : Prop where
  pa : 0 < a
  pc : 0 < c
  top : 4*g+1 = h*k
  shift : n+k = 4*g*a
  next : c+1 = h*a
  key : 4*g*c = h*n+1

theorem data (hn : 0 < n) (hk : k ∣ 4*g+1) (hd : 4*g ∣ n+k) :
    ∃ a h c, Data n g k a h c := by
  obtain ⟨h,eh⟩ := hk
  obtain ⟨a,ea⟩ := hd
  have ph : 0 < h := Nat.pos_of_mul_pos_left (show 0 < k*h by omega)
  have pa : 0 < a := Nat.pos_of_mul_pos_left (show 0 < 4*g*a by omega)
  have big : 4*g*(h*a) = h*n+4*g+1 := by
    calc
      _ = h*(4*g*a) := by ring
      _ = h*n+k*h := by rw [← ea]; ring
      _ = _ := by rw [← eh]; ring
  have two : 2 ≤ h*a := by
    by_contra! lt
    have := Nat.mul_le_mul_left (4*g) (show h*a ≤ 1 by omega)
    omega
  have split : 4*g*(h*a-1+1) = 4*g*(h*a-1)+4*g := by ring
  have next : h*a-1+1 = h*a := by omega
  refine ⟨a,h,h*a-1,pa,by omega,by rw [eh,mul_comm],ea,next,?_⟩
  rw [next] at split
  omega

theorem Data.rep (d : Data n g k a h c) (hn : 0 < n) (hg : 0 < g) :
    Represents n (g*a) (g*a*c) (n*(g*c)) := by
  refine ⟨Nat.mul_pos hg d.pa,Nat.mul_pos (Nat.mul_pos hg d.pa) d.pc,
    Nat.mul_pos hn (Nat.mul_pos hg d.pc),?_⟩
  calc
    _ = n*(g*g*a*c)*(a*(4*g*c)) := by ring
    _ = n*(g*g*a*c)*(n*(h*a)+a) := by rw [d.key]; ring
    _ = n*(g*g*a*c)*(n*(c+1)+a) := by rw [d.next]
    _ = _ := by ring

/-- The test is sufficient for every positive integer. -/
theorem Test.solvable (t : Test n) (hn : 0 < n) : Solvable n := by
  obtain ⟨g,k,hg,hk,hd⟩ := t
  obtain ⟨a,h,c,d⟩ := data hn hk hd
  exact (d.rep hn hg).occurs.solvable

theorem Data.free (d : Data p g k a h c) (hp : p.Prime) (odd : p ≠ 2) (hg : 0 < g) :
    ¬p ∣ g*a*c := by
  have one {m : ℕ} (dv : p ∣ m) (e : 4*g*c = m*(4*g*c/m)) : False := by
    have t : p ∣ h*p+1 := by
      rw [← d.key,e]
      exact dvd_mul_of_dvd_left dv _
    exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_left p h)).mpr t))
  intro dv
  rcases hp.dvd_mul.mp dv with dv | dc
  · rcases hp.dvd_mul.mp dv with dg | da
    · exact one dg (by rw [Nat.mul_div_cancel' ⟨4*c,by ring⟩])
    · have le := Nat.le_of_dvd d.pa da
      have kle : k ≤ 4*g+1 := Nat.le_of_dvd (by omega) ⟨h,by rw [d.top,mul_comm]⟩
      have m1 := Nat.mul_le_mul_left (4*g) le
      have three : 3 ≤ p := by have := hp.two_le; omega
      have m2 := Nat.mul_le_mul_left g three
      have m3 := Nat.le_mul_of_pos_left p hg
      have e : 4*g*p = 4*(g*p) := by ring
      have s := d.shift
      omega
  · exact one dc (by rw [Nat.mul_div_cancel' ⟨4*g,by ring⟩])

/-- Any triple x, xc, Z for an odd prime p not dividing xc passes the test. -/
theorem test_of_rep (hp : p.Prime) (odd : p ≠ 2) (r : Represents p x (x*c) Z)
    (nd : ¬p ∣ x*c) : Test p := by
  obtain ⟨hx,hxc,hZ,eq⟩ := r
  have hc : 0 < c := Nat.pos_of_mul_pos_left hxc
  have nx : ¬p ∣ x := fun d => nd (dvd_mul_of_dvd_left d c)
  have nc : ¬p ∣ c := fun d => nd (dvd_mul_of_dvd_right d x)
  have n4 : ¬p ∣ 4 := by
    intro d
    have d2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from d)
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d2)
  have dZ : p ∣ Z := by
    have d : p ∣ 4*x*(x*c)*Z := ⟨_,eq⟩
    rcases hp.dvd_mul.mp d with d | d
    · rcases hp.dvd_mul.mp d with d | d
      · rcases hp.dvd_mul.mp d with d | d
        · exact absurd d n4
        · exact absurd d nx
      · exact absurd d nd
    · exact d
  obtain ⟨z,rfl⟩ := dZ
  have hz : 0 < z := Nat.pos_of_mul_pos_left hZ
  have E : 4*x*c*z = (c+1)*p*z+x*c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hx)
    calc
      _ = 4*x*(x*c)*(p*z) := by ring
      _ = p*((x*c)*(p*z)+x*(p*z)+x*(x*c)) := eq
      _ = _ := by ring
  have cz : c ∣ z := by
    have d : c ∣ (c+1)*p*z := by
      apply (Nat.dvd_add_iff_left (dvd_mul_left c x)).mpr
      rw [← E]
      exact ⟨4*x*z,by ring⟩
    have co : c.Coprime ((c+1)*p) :=
      Nat.Coprime.mul_right (by simp) (hp.coprime_iff_not_dvd.mpr nc).symm
    exact co.dvd_of_dvd_mul_left d
  obtain ⟨g,rfl⟩ := cz
  have hg : 0 < g := Nat.pos_of_mul_pos_left hz
  have E1 : 4*x*c*g = (c+1)*p*g+x := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      _ = 4*x*c*(c*g) := by ring
      _ = (c+1)*p*(c*g)+x*c := E
      _ = _ := by ring
  have gx : g ∣ x := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left g ((c+1)*p))).mpr
    rw [← E1]
    exact dvd_mul_left g _
  obtain ⟨a,rfl⟩ := gx
  have ha : 0 < a := Nat.pos_of_mul_pos_left hx
  have E2 : 4*g*a*c = (c+1)*p+a := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = 4*(g*a)*c*g := by ring
      _ = (c+1)*p*g+g*a := E1
      _ = _ := by ring
  have na : ¬p ∣ a := fun d => nx (dvd_mul_of_dvd_right d g)
  have ac : a ∣ c+1 := by
    have d : a ∣ (c+1)*p := by
      apply (Nat.dvd_add_iff_left (dvd_refl a)).mpr
      rw [← E2]
      exact ⟨4*g*c,by ring⟩
    exact (hp.coprime_iff_not_dvd.mpr na).symm.dvd_of_dvd_mul_right d
  obtain ⟨h,eh⟩ := ac
  have E3 : 4*g*c = h*p+1 := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      _ = 4*g*a*c := by ring
      _ = (c+1)*p+a := E2
      _ = _ := by rw [eh]; ring
  have lt : p < 4*g*a := by
    by_contra! le
    have := Nat.mul_le_mul_right c le
    have e : (c+1)*p = p*c+p := by ring
    have := hp.pos
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt.le
  have top : h*k = 4*g+1 := by
    have t : 4*g*c+4*g = h*p+h*k := by
      calc
        _ = 4*g*(c+1) := by ring
        _ = h*(4*g*a) := by rw [eh]; ring
        _ = _ := by rw [hk]; ring
    omega
  exact ⟨g,k,hg,⟨h,by rw [mul_comm k h]; exact top.symm⟩,⟨a,hk.symm⟩⟩

/-- For an odd prime, the test is equivalent to a triple whose first
denominator divides the second, with neither a multiple of p. -/
theorem test_iff (hp : p.Prime) (odd : p ≠ 2) :
    Test p ↔ ∃ x c Z, ¬p ∣ x*c ∧ Represents p x (x*c) Z := by
  constructor
  · rintro ⟨g,k,hg,hk,hd⟩
    obtain ⟨a,h,c,d⟩ := data hp.pos hk hd
    exact ⟨g*a,c,p*(g*c),d.free hp odd hg,d.rep hp.pos hg⟩
  · rintro ⟨x,c,Z,nd,r⟩
    exact test_of_rep hp odd r nd

/-- Primes congruent to 3 modulo 4 pass with k = 1. -/
theorem three_mod_four (hm : n%4 = 3) : Test n :=
  ⟨(n+1)/4,1,by omega,one_dvd _,⟨1,by omega⟩⟩

private def hit (n g : ℕ) : Bool := (4*g+1) % (4*g - n%(4*g)) == 0

private theorem test_of_hit (hg : 0 < g) (h : hit n g = true) : Test n := by
  have lt : n%(4*g) < 4*g := Nat.mod_lt _ (by omega)
  have e := Nat.div_add_mod n (4*g)
  have s : 4*g*(n/(4*g)+1) = 4*g*(n/(4*g))+4*g := by ring
  refine ⟨g,4*g - n%(4*g),hg,Nat.dvd_of_mod_eq_zero (by simpa [hit] using h),n/(4*g)+1,?_⟩
  omega

/-- Try g = G−f+1, …, G in increasing order. -/
private def search (n G : ℕ) : ℕ → Bool
  | 0 => false
  | f+1 => hit n (G-f) || search n G f

private theorem test_of_search {G : ℕ} : ∀ f, f ≤ G → search n G f = true → Test n
  | 0, _, h => by simp [search] at h
  | f+1, le, h => by
    rw [search,Bool.or_eq_true] at h
    rcases h with h | h
    · exact test_of_hit (by omega) h
    · exact test_of_search f (by omega) h

/-- Look for an odd divisor 3, 5, …, 2F+1 that is smaller than n. -/
private def composite (n F : ℕ) : ℕ → Bool
  | 0 => false
  | f+1 => (n % (2*(F-f)+1) == 0 && decide (2*(F-f)+1 < n)) || composite n F f

private theorem not_prime {F : ℕ} : ∀ f, f ≤ F → composite n F f = true → ¬n.Prime
  | 0, _, h => by simp [composite] at h
  | f+1, le, h => by
    rw [composite,Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      intro hp
      have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h.1)
      omega
    · exact not_prime f (by omega) h

private def ok (n : ℕ) : Bool :=
  search n 64 64 || composite n 158 158 || search n 5801 5801

private theorem test_of_ok (hp : n.Prime) (h : ok n = true) : Test n := by
  rw [ok,Bool.or_eq_true,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact test_of_search _ le_rfl h
  · exact absurd hp (not_prime _ le_rfl h)
  · exact test_of_search _ le_rfl h

private def block (B : ℕ) : ℕ → Bool
  | 0 => true
  | c+1 => ok (B+4*c) && block B c

private theorem block_ok {B : ℕ} : ∀ c, block B c = true → ∀ i < c, ok (B+4*i) = true
  | 0, _, _, lt => by omega
  | c+1, h, i, lt => by
    rw [block,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l | rfl
    · exact block_ok c h.2 i l
    · exact h.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : block 5 24999 = true := by decide +kernel

/-- Every odd prime below 100000 passes the test. -/
theorem below (hp : p.Prime) (odd : p ≠ 2) (lt : p < 100000) : Test p := by
  have two := hp.two_le
  rcases hp.eq_two_or_odd with e | e
  · exact absurd e odd
  rcases (show p%4 = 3 ∨ p%4 = 1 by omega) with m | m
  · exact three_mod_four m
  have h := block_ok _ checked ((p-5)/4) (by omega)
  rw [show 5+4*((p-5)/4) = p by omega] at h
  exact test_of_ok hp h

end ErdosStraus.Nested
