module

public import ErdosStraus.Opposite
import Mathlib.Data.Nat.ModEq

/-! At shifts 7 and 15, one can work entirely with prime factors of x. -/
public section
namespace ErdosStraus

/-- Remainders of powers of 2, for a = 7 or 15. -/
abbrev PowersOfTwo (a r : ℕ) : Prop := r = 1 ∨ r = 2 ∨ r = 4 ∨ (a = 15 ∧ r = 8)

/-- The other obstruction at shift 15, consisting of units equal to 1 mod 3. -/
abbrev OneModThree15 (r : ℕ) : Prop := r = 1 ∨ r = 4 ∨ r = 7 ∨ r = 13

@[expose] def Outside (a x : ℕ) (H : ℕ → Prop) : Prop :=
  ∃ q, Nat.Prime q ∧ q ∣ x ∧ ¬ H (q % a)

private abbrev Safe (a : ℕ) (H : ℕ → Prop) : Prop :=
  H (1 % a) ∧ ∀ r s : Fin a, H r.val → H s.val →
    H (r.val*s.val % a) ∧ ¬ (a ∣ r.val+s.val ∨ a ∣ 1+4*r.val*s.val)

-- A multiplicatively closed set containing the prime factors contains all divisors.
private theorem escape {p x a : ℕ} (hp : p.Prime) (ha : 2 < a)
    (hap : a < p) (hs : 4*x = p+a) (hit : Slice p x)
    {H : ℕ → Prop} (safe : Safe a H) : Outside a x H := by
  by_contra h
  have ha' : 0 < a := by omega
  have hx : 0 < x := by omega
  have allDiv (d : ℕ) (hd : d ∣ x) : H (d % a) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases h1 : d = 1
      · exact h1.symm ▸ safe.1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
      have hqx := dvd_trans hqd hd
      have hqin : H (q % a) := by
        by_contra hout
        exact h ⟨q, hq, hqx, hout⟩
      obtain ⟨c, rfl⟩ := hqd
      have hcx := dvd_trans (Nat.dvd_mul_left c q) hd
      have hlt : c < q*c := by
        simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (Nat.pos_of_dvd_of_pos hcx hx)
      rw [Nat.mul_mod]
      exact (safe.2 ⟨_, Nat.mod_lt q ha'⟩ ⟨_, Nat.mod_lt c ha'⟩ hqin (ih c hlt hcx)).1
  obtain ⟨u,v,hu,hv,w⟩ := (slice_iff_two_tests hp ha hap hs).mp hit
  apply (safe.2 ⟨_, Nat.mod_lt u ha'⟩ ⟨_, Nat.mod_lt v ha'⟩ (allDiv u hu) (allDiv v hv)).2
  have eu := Nat.mod_modEq u a
  have ev := Nat.mod_modEq v a
  rw [(eu.add ev).dvd_iff (dvd_refl a), (((eu.mul_left 4).mul ev).add_left 1).dvd_iff (dvd_refl a)]
  exact w

-- The last construction uses rs as a divisor, so we must have distinct primes.
private abbrev Rescue (a r s : ℕ) : Prop :=
  a ∣ r+1 ∨ a ∣ 1+4*r ∨ a ∣ r+s ∨ (r ≠ s ∧ a ∣ r*s+1)

private theorem rescue {p x a r s : ℕ} (hp : p.Prime) (ha : 2 < a)
    (hap : a < p) (hs : 4*x = p+a) (hr : r.Prime) (hs' : s.Prime)
    (dr : r ∣ x) (ds : s ∣ x) (w : Rescue a (r % a) (s % a)) : Slice p x := by
  rw [slice_iff_two_tests hp ha hap hs]
  have er := Nat.mod_modEq r a
  have es := Nat.mod_modEq s a
  rcases w with h | h | h | ⟨hne,h⟩
  · exact ⟨r, 1, dr, one_dvd _, Or.inl (((er.add_right 1).dvd_iff (dvd_refl a)).mp h)⟩
  · refine ⟨r, 1, dr, one_dvd _, Or.inr ?_⟩
    rw [mul_one]
    exact (((er.mul_left 4).add_left 1).dvd_iff (dvd_refl a)).mp h
  · exact ⟨r, s, dr, ds, Or.inl (((er.add es).dvd_iff (dvd_refl a)).mp h)⟩
  · have cop := hr.coprime_iff_not_dvd.mpr (fun hd => by
      rcases (Nat.dvd_prime hs').mp hd with h1 | h1
      · exact hr.ne_one h1
      · exact hne (congrArg (· % a) h1))
    exact ⟨r*s, 1, cop.mul_dvd_of_dvd_of_dvd dr ds, one_dvd _,
      Or.inl ((((er.mul es).add_right 1).dvd_iff (dvd_refl a)).mp h)⟩

private theorem unit_rem {a d x p : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hap : a < p) (hs : 4*x = p+a) (hd : d ∣ x) : Nat.gcd (d % a) a = 1 := by
  rw [← Nat.gcd_rec]
  exact (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left_of_dvd hd p)
    (shift_coprime hp ha hap hs)).gcd_eq_one

/-- At the second x, when x is even, one prime outside {1,2,4} suffices. -/
theorem second_slice_iff {p x : ℕ} (hp : p.Prime) (hlt : 7 < p)
    (hs : 4*x = p+7) (even : 2 ∣ x) :
    Slice p x ↔ Outside 7 x (PowersOfTwo 7) := by
  constructor
  · exact fun h => escape hp (by decide) hlt hs h (by decide)
  · rintro ⟨q,hq,dq,out⟩
    have t : ∀ r : Fin 7, Nat.gcd r.val 7 = 1 → ¬ PowersOfTwo 7 r.val →
        Rescue 7 r.val 2 := by decide
    exact rescue hp (by decide) hlt hs hq Nat.prime_two dq even
      (t ⟨_, Nat.mod_lt q (by decide)⟩ (unit_rem hp (by decide) hlt hs dq) out)

/-- At the fourth x, each of the two sets must be escaped. The witnessing
prime factors may coincide. This version also works for odd x. -/
theorem fourth_slice_iff {p x : ℕ} (hp : p.Prime) (hlt : 15 < p)
    (hs : 4*x = p+15) :
    Slice p x ↔ Outside 15 x (PowersOfTwo 15) ∧ Outside 15 x OneModThree15 := by
  constructor
  · exact fun h => ⟨escape hp (by decide) hlt hs h (by decide),
                    escape hp (by decide) hlt hs h (by decide)⟩
  · rintro ⟨⟨r,hr,dr,outr⟩,⟨s,hs',ds,outs⟩⟩
    have t : ∀ i j : Fin 15, Nat.gcd i.val 15 = 1 → Nat.gcd j.val 15 = 1 →
        ¬ PowersOfTwo 15 i.val → ¬ OneModThree15 j.val →
        Rescue 15 i.val j.val ∨ Rescue 15 j.val i.val := by decide
    rcases t ⟨_, Nat.mod_lt r (by decide)⟩ ⟨_, Nat.mod_lt s (by decide)⟩
        (unit_rem hp (by decide) hlt hs dr) (unit_rem hp (by decide) hlt hs ds)
        outr outs with h | h
    · exact rescue hp (by decide) hlt hs hr hs' dr ds h
    · exact rescue hp (by decide) hlt hs hs' hr ds dr h

theorem fourth_slice_even_iff {p x : ℕ} (hp : p.Prime) (hlt : 15 < p)
    (hs : 4*x = p+15) (even : 2 ∣ x) :
    Slice p x ↔ Outside 15 x (PowersOfTwo 15) := by
  rw [fourth_slice_iff hp hlt hs]
  exact and_iff_left ⟨2, Nat.prime_two, even, by decide⟩

end ErdosStraus
