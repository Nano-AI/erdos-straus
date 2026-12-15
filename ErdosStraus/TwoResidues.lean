module

public import ErdosStraus.NoSwap

/-! Fix s and let D run over its divisors. For d = sD and s dividing
the first denominator, the Type I test asks for a divisor of 4sD+1 in
the class −p modulo 4s. The same two remainders a = −p and b = −1/p
modulo 4s work for every D. -/
public section
namespace ErdosStraus

private theorem inverse_cofactor {m a b q v : ℕ} (inv : a*b ≡ 1 [MOD m])
    (same : q ≡ a [MOD m]) (eq : q*v ≡ 1 [MOD m]) : v ≡ b [MOD m] := by
  calc
    v = 1*v := by simp
    _ ≡ a*b*v [MOD m] := inv.symm.mul_right _
    _ ≡ q*b*v [MOD m] := (same.symm.mul_right _).mul_right _
    _ = q*v*b := by ring
    _ ≡ 1*b [MOD m] := eq.mul_right _
    _ = b := by simp

/-- One factor is at most 2s, including when D = s. -/
theorem short_factor {s D q v : ℕ} (hs : 0 < s) (ds : D ∣ s)
    (eq : q*v = 4*s*D+1) : q ≤ 2*s ∨ v ≤ 2*s := by
  by_contra! large
  have low := Nat.mul_le_mul (show 2*s+1 ≤ q by omega) (show 2*s+1 ≤ v by omega)
  have high := Nat.mul_le_mul_left (4*s) (Nat.le_of_dvd hs ds)
  rw [eq,show (2*s+1)*(2*s+1) = 4*s*s+4*s+1 by ring] at low
  omega

private theorem eq_of_short {s q a : ℕ} (hs : 0 < s) (ha : a < 4*s)
    (small : q ≤ 2*s) (eq : q ≡ a [MOD 4*s]) : q = a := by
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (show q < 4*s by omega),Nat.mod_eq_of_lt ha] at eq

/-- The only possible shift and complementary divisor come from the
two least residues. This version keeps the actual shift q. -/
theorem two_residue_cases {s D a b q : ℕ} (hs : 0 < s) (ds : D ∣ s)
    (ha : a < 4*s) (hb : b < 4*s) (inv : a*b ≡ 1 [MOD 4*s])
    (dq : q ∣ 4*s*D+1) (eq : q ≡ a [MOD 4*s]) :
    (a ≤ 2*s ∧ q = a) ∨ (b ≤ 2*s ∧ 4*s*D+1 = b*q) := by
  obtain ⟨v,hv⟩ := dq
  have eq' := inverse_cofactor inv eq (show q*v ≡ 1 [MOD 4*s] by
    rw [← hv]; exact Nat.ModEq.modulus_mul_add)
  rcases short_factor hs ds hv.symm with hq | vs
  · have hqa := eq_of_short hs ha hq eq
    exact Or.inl ⟨by omega,hqa⟩
  · have hvb := eq_of_short hs hb vs eq'
    exact Or.inr ⟨by omega,by rw [hv,hvb,mul_comm q]⟩

private theorem inverse_shift {s D a b q : ℕ} (inv : a*b ≡ 1 [MOD 4*s])
    (hq : 4*s*D+1 = b*q) : q ∣ 4*s*D+1 ∧ q ≡ a [MOD 4*s] :=
  ⟨⟨b,by rw [hq,mul_comm b]⟩,
   inverse_cofactor (by rw [mul_comm b]; exact inv : b*a ≡ 1 [MOD 4*s])
     Nat.ModEq.rfl (by rw [← hq]; exact Nat.ModEq.modulus_mul_add)⟩

/-- To find a divisor in the class a, one can test a and its inverse
b directly. In the second case the desired divisor is (4sD+1)/b. -/
theorem two_residue_iff {s D a b : ℕ} (hs : 0 < s) (ds : D ∣ s)
    (ha : a < 4*s) (hb : b < 4*s) (inv : a*b ≡ 1 [MOD 4*s]) :
    (∃ q, q ∣ 4*s*D+1 ∧ q ≡ a [MOD 4*s]) ↔
      (a ≤ 2*s ∧ a ∣ 4*s*D+1) ∨ (b ≤ 2*s ∧ b ∣ 4*s*D+1) := by
  constructor
  · rintro ⟨q,dq,eq⟩
    rcases two_residue_cases hs ds ha hb inv dq eq with ⟨sa,rfl⟩ | ⟨sb,hq⟩
    · exact Or.inl ⟨sa,dq⟩
    · exact Or.inr ⟨sb,q,hq⟩
  · rintro (⟨_,dv⟩ | ⟨_,q,hq⟩)
    · exact ⟨a,dv,Nat.ModEq.rfl⟩
    · exact ⟨q,inverse_shift inv hq⟩

/-- Enforce a strict upper bound on the shift without a size condition
on s. The inverse branch uses 4sD+1 < bp to avoid division. -/
theorem two_residue_below_iff {p s D a b : ℕ} (hs : 0 < s) (ds : D ∣ s)
    (ha : a < 4*s) (hb : b < 4*s) (inv : a*b ≡ 1 [MOD 4*s]) :
    (∃ q, q ∣ 4*s*D+1 ∧ q ≡ a [MOD 4*s] ∧ q < p) ↔
      (a ≤ 2*s ∧ a ∣ 4*s*D+1 ∧ a < p) ∨
      (b ≤ 2*s ∧ b ∣ 4*s*D+1 ∧ 4*s*D+1 < b*p) := by
  constructor
  · rintro ⟨q,dq,eq,lt⟩
    rcases two_residue_cases hs ds ha hb inv dq eq with ⟨sa,rfl⟩ | ⟨sb,hq⟩
    · exact Or.inl ⟨sa,dq,lt⟩
    · have bp := Nat.pos_of_mul_pos_right (show 0 < b*q by omega)
      exact Or.inr ⟨sb,⟨q,hq⟩,by rw [hq]; exact Nat.mul_lt_mul_of_pos_left lt bp⟩
  · rintro (⟨_,dv,lt⟩ | ⟨_,⟨q,hq⟩,lt⟩)
    · exact ⟨a,dv,Nat.ModEq.rfl,lt⟩
    · obtain ⟨dq,eq⟩ := inverse_shift inv hq
      rw [hq] at lt
      exact ⟨q,dq,eq,Nat.lt_of_mul_lt_mul_left lt⟩

/-- The two candidates depend only on s and the residue class, so the
entire family can be tested without factoring any number 4sD+1. -/
theorem two_residue_family_iff {s a b : ℕ} (hs : 0 < s)
    (ha : a < 4*s) (hb : b < 4*s) (inv : a*b ≡ 1 [MOD 4*s]) :
    (∃ D, D ∣ s ∧ ∃ q, q ∣ 4*s*D+1 ∧ q ≡ a [MOD 4*s]) ↔
      (a ≤ 2*s ∧ ∃ D, D ∣ s ∧ a ∣ 4*s*D+1) ∨
      (b ≤ 2*s ∧ ∃ D, D ∣ s ∧ b ∣ 4*s*D+1) := by
  constructor
  · rintro ⟨D,ds,hit⟩
    rcases (two_residue_iff hs ds ha hb inv).mp hit with ⟨sa,da⟩ | ⟨sb,db⟩
    · exact Or.inl ⟨sa,D,ds,da⟩
    · exact Or.inr ⟨sb,D,ds,db⟩
  · rintro (⟨sa,D,ds,da⟩|⟨sb,D,ds,db⟩)
    · exact ⟨D,ds,(two_residue_iff hs ds ha hb inv).mpr (Or.inl ⟨sa,da⟩)⟩
    · exact ⟨D,ds,(two_residue_iff hs ds ha hb inv).mpr (Or.inr ⟨sb,db⟩)⟩

/-- If both short candidates pass at the same D, they are complementary
divisors. The descent rules out any extra common multiple. -/
theorem two_residue_overlap {s D a b : ℕ} (ds : D ∣ s) (am : a%4 = 3)
    (inv : a*b ≡ 1 [MOD 4*s]) (da : a ∣ 4*s*D+1) (db : b ∣ 4*s*D+1) :
    a*b = 4*s*D+1 := by
  obtain ⟨q,hq⟩ := db
  obtain ⟨dv,cq⟩ := inverse_shift inv hq
  rw [mul_assoc] at da dv
  have sq : s*D ∣ s^2 := by rw [pow_two]; exact Nat.mul_dvd_mul_left _ ds
  have aq := shift_residue_inj (by decide : 1 < 4) sq da dv (by omega) cq.symm
  rw [aq,hq,mul_comm q]

/-- A divisor test with a denominator bound only on its actual shift. -/
theorem slice_of_typeI_residue {p s D q : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (ds : D ∣ s) (dq : q ∣ 4*s*D+1) (lt : q < p) (hit : 4*s ∣ p+q) :
    ∃ x, 4*x = p+q ∧ s ∣ x ∧ Slice p x := by
  obtain ⟨k,hk⟩ := hit
  have eq : 4*(s*k) = p+q := by rw [hk,mul_assoc]
  have hq : 2 < q := by omega
  refine ⟨s*k,eq,dvd_mul_right _ _,(slice_iff_two_tests hp hq lt eq).mpr ?_⟩
  exact ⟨s,D,dvd_mul_right _ _,dvd_trans ds (dvd_mul_right _ _),
    Or.inr (by rw [add_comm]; exact dq)⟩

/-- With 4s²+1 < p both candidates automatically yield shifts below
p whenever they pass. The resulting x is divisible by s. -/
theorem slice_of_two_residues {p s a b : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (big : 4*s^2+1 < p) (ha : a < 4*s) (hb : b < 4*s)
    (inv : a*b ≡ 1 [MOD 4*s]) (pa : 4*s ∣ p+a)
    (hit : (a ≤ 2*s ∧ ∃ D, D ∣ s ∧ a ∣ 4*s*D+1) ∨
           (b ≤ 2*s ∧ ∃ D, D ∣ s ∧ b ∣ 4*s*D+1)) :
    ∃ x, s ∣ x ∧ Slice p x := by
  have hs : 0 < s := by omega
  obtain ⟨D,ds,q,dq,qa⟩ := (two_residue_family_iff hs ha hb inv).mpr hit
  have small := Nat.mul_le_mul_left (4*s) (Nat.le_of_dvd hs ds)
  rw [mul_assoc 4 s s,← pow_two] at small
  have lt : q < p := by
    have := Nat.le_of_dvd (by omega : 0 < 4*s*D+1) dq
    omega
  have pq : 4*s ∣ p+q := ((qa.add_left p).dvd_iff (dvd_refl _)).mpr pa
  obtain ⟨x,_,sx,sol⟩ := slice_of_typeI_residue hp hm ds dq lt pq
  exact ⟨x,sx,sol⟩

end ErdosStraus
