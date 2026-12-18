module

public import ErdosStraus.NestedForms
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The one-divisor test as a coin problem. Pay an amount N with coins of
values b and c, coprime, and count the ways. Adding bc to N adds exactly
one way, the amount bc−b−c cannot be paid, and every larger amount can
(Sylvester). So (K+1)bc−b−c is the largest amount with exactly K ways.

A prime p ≡ 1 modulo 4 passes the test exactly when it is the largest
amount with exactly K ways for some coins b ≡ 3 modulo 4 and some
K ≡ 2 modulo 4. When K ≡ 3 modulo 4 the classical family solves the
equation, for any coins and any n.

The pairs (b, c) with bc dividing p+b+c come in swapped couples apart
from (1, 1), so for a prime p ≠ 3 their number is odd.
-/
public section
namespace ErdosStraus.Nested
open Coordinate

/-- The number of ways to pay N with coins b and c. -/
@[expose] def reps (b c N : ℕ) : ℕ :=
  ((Finset.range (N+1) ×ˢ Finset.range (N+1)).filter fun x => b*x.1 + c*x.2 = N).card

private def sols (b c N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter fun x => b*x.1 + c*x.2 = N

private theorem reps_def {b c N : ℕ} : reps b c N = (sols b c N).card := rfl

private theorem mem_sols {b c N : ℕ} (hb : 0 < b) (hc : 0 < c) {x : ℕ × ℕ} :
    x ∈ sols b c N ↔ b*x.1 + c*x.2 = N := by
  simp only [sols, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro e
  constructor <;> nlinarith

/-- Two payments using fewer than c coins b are the same. -/
private theorem uniq {b c x y x' y' : ℕ} (hc : 0 < c) (co : b.Coprime c)
    (e : b*x + c*y = b*x' + c*y') (hx : x < c) (hx' : x' < c) : x = x' ∧ y = y' := by
  have m : b*x ≡ b*x' [MOD c] := by
    unfold Nat.ModEq
    simpa [Nat.add_mul_mod_self_left] using congrArg (· % c) e
  have := Nat.ModEq.cancel_left_of_coprime co.symm m
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at this
  subst this
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hc (by omega)⟩

/-- Sylvester: every amount above bc−b−c can be paid with fewer than c coins b. -/
private theorem pay {b c N : ℕ} (hc : 0 < c) (co : b.Coprime c)
    (lt : b*c < N + b + c) : ∃ x y, x < c ∧ b*x + c*y = N := by
  obtain ⟨x, hx, m⟩ := Nat.exists_mul_mod_eq_of_coprime N co hc.ne'
  have le : b*(x+1) ≤ b*c := Nat.mul_le_mul_left b hx
  have s : b*(x+1) = b*x + b := by ring
  rcases Nat.lt_or_ge N (b*x) with h | h
  · obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' h.le).mp (show N ≡ b*x [MOD c] from m.symm)
    have : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have := Nat.le_mul_of_pos_right c this
    omega
  · obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' h).mp m
    exact ⟨x, y, hx, by omega⟩

private theorem sum_le {b c : ℕ} (hb : 0 < b) (hc : 0 < c) : b + c ≤ b*c + 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  nlinarith [Nat.zero_le (b*c)]

theorem reps_add {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c) (N : ℕ) :
    reps b c (N + b*c) = reps b c N + 1 := by
  rw [reps_def, reps_def, ← Finset.card_filter_add_card_filter_not (fun x : ℕ × ℕ => c ≤ x.1)]
  congr 1
  · apply Finset.card_nbij' (fun x => (x.1 - c, x.2)) (fun x => (x.1 + c, x.2))
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, mem_sols hb hc] at h ⊢
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h.2
      have : b*(c+t) = b*c + b*t := by ring
      simp only [Nat.add_sub_cancel_left]
      omega
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, mem_sols hb hc] at h ⊢
      have : b*(x+c) = b*x + b*c := by ring
      omega
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter] at h
      have hx : c ≤ x := h.2
      show (x - c + c, y) = (x, y)
      rw [Nat.sub_add_cancel hx]
    · rintro ⟨x, y⟩ -
      simp
  · obtain ⟨x₀, y₀, hx₀, e₀⟩ := pay hc co (N := N + b*c) (by omega)
    rw [Finset.card_eq_one]
    refine ⟨(x₀, y₀), ?_⟩
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_sols hb hc, Finset.mem_singleton, Prod.mk.injEq, not_le]
    constructor
    · rintro ⟨e, hx⟩
      exact uniq hc co (e.trans e₀.symm) hx hx₀
    · rintro ⟨rfl, rfl⟩
      exact ⟨e₀, hx₀⟩

/-- Every number above (k+1)bc − b − c has more than k representations. -/
theorem reps_gt {b c N k : ℕ} (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c)
    (lt : (k+1)*b*c < N + b + c) : k < reps b c N := by
  induction k generalizing N with
  | zero =>
    obtain ⟨x, y, -, e⟩ := pay hc co (by simpa using lt)
    rw [reps_def]
    exact Finset.card_pos.mpr ⟨(x, y), (mem_sols hb hc).mpr e⟩
  | succ k ih =>
    have big : b*c ≤ N := by
      have : (k+1+1)*b*c = k*(b*c) + 2*(b*c) := by ring
      have := sum_le hb hc
      omega
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' big
    rw [reps_add hb hc co]
    have : (k+1+1)*b*c = (k+1)*b*c + b*c := by ring
    have := ih (N := M) (by omega)
    omega

private theorem reps_zero {b c N : ℕ} (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c)
    (e : N + b + c = b*c) : reps b c N = 0 := by
  rw [reps_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ h
  rw [mem_sols hb hc] at h
  simp only at h
  have t : b*(x+1) + c*(y+1) = b*c := by
    have : b*(x+1) + c*(y+1) = b*x + c*y + b + c := by ring
    omega
  have d : b ∣ c*(y+1) :=
    (Nat.dvd_add_right (dvd_mul_right b (x+1))).mp (t ▸ dvd_mul_right b c)
  have le := Nat.mul_le_mul_left c (Nat.le_of_dvd (by omega) (co.dvd_of_dvd_mul_left d))
  have : c*b = b*c := by ring
  have := Nat.le_mul_of_pos_right b (show 0 < x+1 by omega)
  omega

private theorem reps_le_one {b c N : ℕ} (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c)
    (lt : N < b*c) : reps b c N ≤ 1 := by
  rw [reps_def, Finset.card_le_one]
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h'
  rw [mem_sols hb hc] at h h'
  have hx : x < c := Nat.lt_of_mul_lt_mul_left (a := b) (by
    have := Nat.le_mul_of_pos_right (b*x) (show 0 < 1 by omega); nlinarith)
  have hx' : x' < c := Nat.lt_of_mul_lt_mul_left (a := b) (by nlinarith)
  obtain ⟨rfl, rfl⟩ := uniq hc co (h.trans h'.symm) hx hx'
  rfl

/-- (k+1)bc − b − c has exactly k representations. -/
theorem reps_eq {b c N k : ℕ} (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c)
    (e : N + b + c = (k+1)*b*c) : reps b c N = k := by
  induction k generalizing N with
  | zero => exact reps_zero hb hc co (by simpa using e)
  | succ k ih =>
    have bc := Nat.mul_pos hb hc
    rcases Nat.lt_or_ge N (b*c) with lt | big
    · have : k = 0 := by
        rcases k with _ | k
        · rfl
        have : (k+1+1+1)*b*c = k*(b*c) + 3*(b*c) := by ring
        have := sum_le hb hc
        omega
      subst this
      have : (0+1+1)*b*c = 2*(b*c) := by ring
      have := reps_gt hb hc co (k := 0) (N := N) (by simp; omega)
      have := reps_le_one hb hc co lt
      omega
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' big
      have : (k+1+1)*b*c = (k+1)*b*c + b*c := by ring
      rw [reps_add hb hc co, ih (by omega)]

/-- n is the largest number with exactly K representations by b and c. -/
@[expose] def Largest (b c K n : ℕ) : Prop := reps b c n = K ∧ ∀ N, n < N → K < reps b c N

/-- The largest number with exactly K representations is (K+1)bc − b − c. -/
theorem largest_iff {b c K n : ℕ} (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c) :
    Largest b c K n ↔ n + b + c = (K+1)*b*c := by
  constructor
  · rintro ⟨r, big⟩
    rcases lt_trichotomy (n + b + c) ((K+1)*b*c) with lt | e | lt
    · obtain ⟨N, hN⟩ : ∃ N, N + b + c = (K+1)*b*c := ⟨(K+1)*b*c - b - c, by omega⟩
      have := big N (by omega)
      rw [reps_eq hb hc co hN] at this
      omega
    · exact e
    · have := reps_gt hb hc co lt
      omega
  · intro e
    exact ⟨reps_eq hb hc co e, fun N lt => reps_gt hb hc co (by omega)⟩

/-- The one-divisor test in the language of the coin problem. -/
theorem test_iff_coins {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    Test p ↔ ∃ b c K, b.Coprime c ∧ 0 < c ∧ b % 4 = 3 ∧ K % 4 = 2 ∧ Largest b c K p := by
  rw [test_iff_cubic]
  constructor
  · rintro ⟨h, k, a, ha, e, m⟩
    have hk : k % 4 = 3 := by
      have : h*k*a % 4 = a % 4 := by rw [Nat.mul_mod, m, one_mul, Nat.mod_mod]
      omega
    have hh : h % 4 = 3 := by
      rw [Nat.mul_mod, hk] at m
      omega
    have co : k.Coprime a := by
      have s : Nat.gcd k a ∣ p + (k + a) := by
        rw [← add_assoc, ← e]
        exact Dvd.dvd.mul_left (Nat.gcd_dvd_right k a) _
      have dp := (Nat.dvd_add_left (dvd_add (Nat.gcd_dvd_left k a) (Nat.gcd_dvd_right k a))).mp s
      rcases (Nat.dvd_prime hp).mp dp with g | g
      · exact g
      exfalso
      obtain ⟨k', rfl⟩ : p ∣ k := g ▸ Nat.gcd_dvd_left k a
      obtain ⟨a', rfl⟩ : p ∣ a := g ▸ Nat.gcd_dvd_right _ a
      have pp := hp.pos
      have E : h*p*(k'*a') = 1 + k' + a' := by
        apply Nat.eq_of_mul_eq_mul_left pp
        calc
          _ = h*(p*k')*(p*a') := by ring
          _ = _ := by rw [e]; ring
      have k1 : 0 < k' := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have a1 : 0 < a' := Nat.pos_of_mul_pos_left ha
      have p5 : 5 ≤ h*p := by
        have := hp.two_le
        exact le_trans (by omega) (Nat.mul_le_mul (show 1 ≤ h by omega) (show 5 ≤ p by omega))
      have := Nat.mul_le_mul_right (k'*a') p5
      have := Nat.le_mul_of_pos_right k' a1
      have := Nat.le_mul_of_pos_left a' k1
      omega
    refine ⟨k, a, h-1, co, ha, hk, by omega, (largest_iff (by omega) ha co).mpr ?_⟩
    rw [show h-1+1 = h by omega]
    omega
  · rintro ⟨b, c, K, co, hc, hb, hK, l⟩
    refine ⟨K+1, b, c, hc, ((largest_iff (by omega) hc co).mp l).symm, ?_⟩
    rw [Nat.mul_mod, hb]
    omega

/-- The classical family: K ≡ 3 mod 4 gives a solution. -/
theorem solvable_of_coins {n b c K : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (co : b.Coprime c) (hK : K % 4 = 3) (l : Largest b c K n) : Solvable n :=
  solvable_of_cubic hn hb hc ((largest_iff hb hc co).mp l).symm
    (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))

/-- The pairs (b,c) with bc ∣ p+b+c, as a finite set. -/
@[expose] def pairs (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (p+2) ×ˢ Finset.Icc 1 (p+2)).filter fun x => x.1*x.2 ∣ p + x.1 + x.2)

private theorem pair_le {p b c : ℕ} (hb : 0 < b) (hc : 0 < c) (d : b*c ∣ p + b + c) :
    b ≤ p+2 := by
  rcases Nat.lt_or_ge c 2 with c1 | c2
  · obtain rfl : c = 1 := by omega
    rw [mul_one, show p + b + 1 = b + (p+1) by ring] at d
    exact le_trans (Nat.le_of_dvd (by omega) ((Nat.dvd_add_right dvd_rfl).mp d)) (by omega)
  · have le := Nat.le_of_dvd (by omega) d
    obtain ⟨b, rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c', c = c'+2 := ⟨c-2, by omega⟩
    have : (b+1)*(c+2) = b*c + 2*b + c + 2 := by ring
    omega

theorem mem_pairs {p b c : ℕ} : (b, c) ∈ pairs p ↔ 0 < b ∧ 0 < c ∧ b*c ∣ p + b + c := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨b1, -⟩, c1, -⟩, d⟩
    exact ⟨b1, c1, d⟩
  · rintro ⟨hb, hc, d⟩
    refine ⟨⟨⟨hb, pair_le hb hc d⟩, hc, pair_le hc hb ?_⟩, d⟩
    rwa [mul_comm, add_right_comm]

/-- Their number is odd, because the swap fixes only (1,1). -/
theorem odd_pairs {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : Odd (pairs p).card := by
  set s := pairs p
  have sym : ∀ {b c}, (b, c) ∈ s → (c, b) ∈ s := by
    intro b c h
    rw [mem_pairs] at h ⊢
    obtain ⟨hb, hc, d⟩ := h
    exact ⟨hc, hb, by rwa [mul_comm, add_right_comm]⟩
  have diag : s.filter (fun x => x.1 = x.2) = {(1, 1)} := by
    ext ⟨b, c⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, s, mem_pairs]
    constructor
    · rintro ⟨⟨hb, -, d⟩, rfl⟩
      have db : b ∣ p := by
        have := (dvd_mul_right b b).trans d
        rw [add_assoc] at this
        exact (Nat.dvd_add_left (dvd_add dvd_rfl dvd_rfl)).mp this
      rcases (Nat.dvd_prime hp).mp db with b1 | bp
      · exact ⟨b1, b1⟩
      · exfalso
        rw [bp] at d
        have le := Nat.le_of_dvd (by omega) d
        have : p ≤ 3 := Nat.le_of_mul_le_mul_right (show p*p ≤ 3*p by omega) hp.pos
        have := hp.two_le
        interval_cases p <;> omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨by omega, by omega, by simp⟩, rfl⟩
  have e1 := Finset.card_filter_add_card_filter_not (s := s) (fun x : ℕ × ℕ => x.1 = x.2)
  have e2 := Finset.card_filter_add_card_filter_not
    (s := s.filter (fun x : ℕ × ℕ => ¬x.1 = x.2)) (fun x : ℕ × ℕ => x.1 < x.2)
  have sw : ((s.filter (fun x : ℕ × ℕ => ¬x.1 = x.2)).filter (fun x => x.1 < x.2)).card =
      ((s.filter (fun x : ℕ × ℕ => ¬x.1 = x.2)).filter (fun x => ¬x.1 < x.2)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Prod.swap_prod_mk] at h ⊢
      exact ⟨⟨sym h.1.1, by omega⟩, by omega⟩
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Prod.swap_prod_mk] at h ⊢
      exact ⟨⟨sym h.1.1, by omega⟩, by omega⟩
    · intro x _; simp
    · intro x _; simp
  rw [diag, Finset.card_singleton] at e1
  exact ⟨((s.filter (fun x : ℕ × ℕ => ¬x.1 = x.2)).filter (fun x => x.1 < x.2)).card, by omega⟩

end ErdosStraus.Nested
