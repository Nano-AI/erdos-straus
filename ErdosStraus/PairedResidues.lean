module

public import ErdosStraus.Paired

/-! Exactly when the divisor construction with {a,c} = {2,3} works.
The two obstruction sets are subgroups of the units modulo 24. -/
public section
namespace ErdosStraus

abbrev GroupA24 (r : ℕ) : Prop := r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11
abbrev GroupB24 (r : ℕ) : Prop := r = 1 ∨ r = 5 ∨ r = 13 ∨ r = 17

@[expose] def Confined24 (n : ℕ) : Prop :=
  (∀ r : ℕ, r.Prime → r ∣ n → GroupA24 (r%24)) ∨
  (∀ r : ℕ, r.Prime → r ∣ n → GroupB24 (r%24))

private theorem closed_divisors {n : ℕ} (hn : 0 < n) (H : ℕ → Prop) (one : H 1)
    (mul : ∀ r s : Fin 24, H r.val → H s.val → H (r.val*s.val%24))
    (all : ∀ r : ℕ, r.Prime → r ∣ n → H (r%24)) (q : ℕ) (dv : q ∣ n) : H (q%24) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases eq : q = 1
    · subst q; exact one
    obtain ⟨r,hr,s,rfl⟩ := Nat.exists_prime_and_dvd eq
    have sd := dvd_trans (dvd_mul_left s r) dv
    have lt : s < r*s := by
      simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (Nat.pos_of_dvd_of_pos sd hn)
    rw [Nat.mul_mod]
    exact mul ⟨_,Nat.mod_lt r (by decide)⟩ ⟨_,Nat.mod_lt s (by decide)⟩
      (all r hr (dvd_trans (dvd_mul_right _ _) dv)) (ih s lt sd)

-- If a divisor is 19 modulo 24, its complementary divisor is 23.
private theorem allowed24 {n : ℕ} (mod : n%24 = 5)
    (miss : ¬∃ q : ℕ, q ∣ n ∧ q%24 = 23) {r : ℕ} (dr : r ∣ n) :
    GroupA24 (r%24) ∨ GroupB24 (r%24) := by
  obtain ⟨s,eq⟩ := dr
  have check : ∀ u v : Fin 24, u.val*v.val%24 = 5 → u.val ≠ 23 → v.val ≠ 23 →
      GroupA24 u.val ∨ GroupB24 u.val := by decide +kernel
  apply check ⟨_,Nat.mod_lt r (by decide)⟩ ⟨_,Nat.mod_lt s (by decide)⟩
  · rwa [eq,Nat.mul_mod] at mod
  · exact fun h => miss ⟨r,⟨s,eq⟩,h⟩
  · exact fun h => miss ⟨s,by rw [eq]; exact dvd_mul_left _ _,h⟩

theorem divisor23_iff {n : ℕ} (mod : n%24 = 5) :
    (∃ q : ℕ, q ∣ n ∧ q%24 = 23) ↔ ¬ Confined24 n := by
  constructor
  · rintro ⟨q,dv,rq⟩ (ha|hb)
    · have h := closed_divisors (by omega : 0 < n) GroupA24 (by decide)
        (by decide +kernel) ha q dv
      rw [rq] at h
      exact (by decide : ¬GroupA24 23) h
    · have h := closed_divisors (by omega : 0 < n) GroupB24 (by decide)
        (by decide +kernel) hb q dv
      rw [rq] at h
      exact (by decide : ¬GroupB24 23) h
  · intro out
    by_contra miss
    unfold Confined24 at out
    push Not at out
    obtain ⟨⟨r,hr,dr,ra⟩,⟨s,hs,ds,sb⟩⟩ := out
    have ra : ¬ GroupA24 (r%24) := by unfold GroupA24; omega
    have sb : ¬ GroupB24 (s%24) := by unfold GroupB24; omega
    have rb := (allowed24 mod miss dr).resolve_left ra
    have sa := (allowed24 mod miss ds).resolve_right sb
    have ne : r ≠ s := fun e => ra (e ▸ sa)
    have cop := hr.coprime_iff_not_dvd.mpr (fun h =>
      ((Nat.dvd_prime hs).mp h).elim hr.ne_one ne)
    have both := allowed24 mod miss (cop.mul_dvd_of_dvd_of_dvd dr ds)
    rw [Nat.mul_mod] at both
    unfold GroupA24 at ra sa both
    unfold GroupB24 at rb sb both
    rcases rb with h | h | h | h <;> rcases sa with g | g | g | g <;>
      rw [h,g] at both <;> omega

/-- The missing shift is automatically below p. Its complementary
factor has remainder 19, while c is at most 3. -/
theorem paired_of_escape24 {p a c : ℕ} (hp : p.Prime) (hm : p%24 = 1)
    (ac : (a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2))
    (outside : ¬Confined24 (p*c+a)) : ∃ t, 0 < t ∧ PairedAt p t := by
  have rem : (p*c+a)%24 = 5 := by
    rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  obtain ⟨q,dv,mq⟩ := (divisor23_iff rem).mpr outside
  obtain ⟨b,eb⟩ := dv
  have mb : b%24 = 19 := by
    rw [eb,Nat.mul_mod,mq] at rem; omega
  have := Nat.mul_le_mul_left q (show 19 ≤ b by omega)
  refine ⟨(q+1)/4,by omega,paired_of_factor hp (a := a) (c := c)
    (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_⟩
  · rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · rw [show a*c = 6 by rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl]; omega
  · rw [show a*c = 6 by rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl]; omega
  · rw [show 4*((q+1)/4)-1 = q by omega]; exact ⟨b,eb⟩

end ErdosStraus
