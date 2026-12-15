module

public import ErdosStraus.Exchange
public import ErdosStraus.CheckRound
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite certificate that a proposed set of vertices is closed under
every single exchange. The factorization of the reduced denominator
and the prime certificates are inputs. No external factorizer is trusted.
-/
public section
namespace ErdosStraus.Exchange
open ErdosStraus.Pointwise ErdosStraus.CheckRound
variable {p a b c L N d : ℕ} {vs : List Triple}

/-- Test the divisors of the square of a factored integer. Repeated
primes may create harmless duplicates. -/
@[expose] def scan (f : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], u => f u
  | q::qs, u => scan f qs u && scan f qs (u*q) && scan f qs (u*q*q)

theorem scan_sound {qs : List ℕ} {f : ℕ → Bool} {u : ℕ} (pr : Primes qs)
    (check : scan f qs u = true) (dv : d ∣ qs.prod^2) : f (u*d) = true := by
  induction qs generalizing u d with
  | nil =>
    simp only [List.prod_nil,one_pow] at dv
    simpa only [scan,Nat.eq_one_of_dvd_one dv,mul_one] using check
  | cons q qs ih =>
    rw [Primes] at pr
    rw [scan,Bool.and_eq_true,Bool.and_eq_true] at check
    rw [List.prod_cons,mul_pow] at dv
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    obtain ⟨e,he,rfl⟩ := (Nat.dvd_prime_pow pr.1).mp hi
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl|rfl|rfl
    · simpa using ih pr.2 check.1.1 hj
    · rw [pow_one,← mul_assoc]
      exact ih pr.2 check.1.2 hj
    · rw [pow_two,← mul_assoc,← mul_assoc]
      exact ih pr.2 check.2 hj

/-- For b ≤ c with 1/b + 1/c = L/N, the smaller factor Lb−N
is a divisor of N² at most N. -/
theorem completing_pair (hL : 0 < L) (hN : 0 < N) (hb : 0 < b) (bc : b ≤ c)
    (bal : L*b*c = N*(b+c)) :
    ∃ d : ℕ, d ∣ N^2 ∧ d ≤ N ∧ (N+d)%L = 0 ∧
      (N+d)/L = b ∧ (N+N^2/d)/L = c := by
  have lo : N < L*b := Nat.lt_of_mul_lt_mul_right (a := c) (by
    rw [bal]; exact Nat.mul_lt_mul_of_pos_left (by omega) hN)
  have hi : L*b ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ (hb.trans_le bc)
    rw [bal,show 2*N*c=N*(c+c) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have up := Nat.mul_le_mul_left L bc
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lo.le
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (lo.le.trans up)
  have dp : 0 < d := by omega
  have de : d*e=N^2 := by
    have f : (N+d)*(N+e) = N*((N+d)+(N+e)) := by
      rw [← hd,← he]
      calc
        _ = L*(L*b*c) := by ring
        _ = _ := by rw [bal]; ring
    ring_nf at f ⊢
    omega
  refine ⟨d,⟨e,de.symm⟩,by omega,Nat.dvd_iff_mod_eq_zero.mp ⟨b,hd.symm⟩,?_,?_⟩
  · rw [← hd,Nat.mul_div_cancel_left _ hL]
  · rw [← de,Nat.mul_div_cancel_left _ dp,← he,Nat.mul_div_cancel_left _ hL]

/-- Test both completions when the smaller divisor is a candidate.
The pair is determined, so a single membership lookup suffices. -/
@[expose] def inside (vs : List Triple) (a L N d : ℕ) : Bool :=
  if d ≤ N ∧ (N+d)%L = 0 then
    vs.contains (insertEntry a ((N+d)/L) ((N+N^2/d)/L))
  else true

theorem checkRow (L N : ℕ) (fs : List ℕ) (pr : Primes fs)
    (data : 0 < p ∧ 0 < a ∧ 0 < L ∧ 0 < N ∧ L*(p*a)+N*p = N*a ∧ fs.prod = N)
    (run : scan (inside vs a L N) fs 1 = true) : ClosedAt p vs a := by
  obtain ⟨hp,ha,hL,hN,eq,prod⟩ := data
  intro b c hb bc e
  have bal : L*b*c=N*(b+c) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp ha)
    apply Nat.add_left_cancel (n := N*p*(b*c))
    calc
      _ = (L*(p*a)+N*p)*(b*c) := by ring
      _ = N*(a*b*c) := by rw [eq]; ring
      _ = _ := by rw [e]; ring
  obtain ⟨d,hd,small,rem,be,ce⟩ := completing_pair hL hN hb bc bal
  rw [← prod] at hd
  have f := scan_sound pr run hd
  rw [one_mul,inside,ite_eq_left ⟨small,rem⟩,be,ce] at f
  exact List.contains_iff_mem.mp f

@[expose] def ClosedList (p : ℕ) (vs : List Triple) : List ℕ → Prop
  | [] => True
  | a::as => ClosedAt p vs a ∧ ClosedList p vs as

theorem closed_of_list {ds : List ℕ} (closed : ClosedList p vs ds) :
    ∀ a ∈ ds, ClosedAt p vs a := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [ClosedList] at closed
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact closed.1
    · exact ih closed.2 b h

@[expose] def covered (vs : List Triple) (ds : List ℕ) : Bool :=
  vs.all fun v => ds.contains v.1 && ds.contains v.2.1 && ds.contains v.2.2

theorem covered_sound {ds : List ℕ} (h : covered vs ds = true) :
    ∀ v ∈ vs, v.1 ∈ ds ∧ v.2.1 ∈ ds ∧ v.2.2 ∈ ds := by
  simpa only [covered,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem,and_assoc] using h

@[expose] def misses (vs : List Triple) : Bool :=
  vs.all fun v => decide (¬(4 ∣ v.1 ∧ 4 ∣ v.2.1 ∧ 4 ∣ v.2.2))

theorem misses_sound (h : misses vs = true) : ∀ v ∈ vs, ¬Target v := by
  simpa only [misses,List.all_eq_true,decide_eq_true_eq,Target] using h

end ErdosStraus.Exchange
