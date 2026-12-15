module

public import ErdosStraus.IndexSixFactors

/-! Two instances of the index-six criterion. At 31 the two sets can
be written as explicit lists of values of the fifth-power map. -/
public section
namespace ErdosStraus

@[expose] def fifth31 (d : ℕ) : ZMod 31 := (d : ZMod 31)^5
abbrev InQ31 (z : ZMod 31) : Prop := z = 1 ∨ z = 5 ∨ z = 25
abbrev InE31 (z : ZMod 31) : Prop := z = 1 ∨ z = 6 ∨ z = 26

private theorem order31 : IsPrimitiveRoot (2 : ZMod 31) 5 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  have e : ∀ i : Fin 5, 0 < i.val → (2 : ZMod 31)^i.val ≠ 1 := by decide +kernel
  exact fun i hi lt => e ⟨i,lt⟩ hi

private theorem values31 (z : ZMod 31) :
    (CubeClass z ↔ InQ31 z) ∧ (NarrowClass z ↔ InE31 z) := by
  revert z
  unfold CubeClass NarrowClass InQ31 InE31
  decide +kernel

/-- Shift 31 fails exactly when all divisor fifth powers of m stay in
{1,5,25}, or all stay in {1,6,26}. The latter set is not a subgroup. -/
theorem shift_thirty_one_iff {p m : ℕ} (hp : p.Prime) (lt : 31 < p) (eq : 16*m = p+31) :
    Slice p (4*m) ↔ (∃ r, r ∣ m ∧ ¬InQ31 (fifth31 r)) ∧
      (∃ s, s ∣ m ∧ ¬InE31 (fifth31 s)) := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have test := index_six_iff (a := 2) (m := m) hp lt (by omega) (by decide : 31 = 6*5+1)
    order31 (by decide) (by decide)
  simpa only [show (2 : ℕ)^2 = 4 by decide,fifth31,(values31 _).1,(values31 _).2] using test

/-- Failure can also be read directly from the prime factorization of m. -/
theorem no_shift_thirty_one_iff {p m : ℕ} (hp : p.Prime) (lt : 31 < p) (eq : 16*m = p+31) :
    ¬Slice p (4*m) ↔ CubePrimes 31 5 m ∨ NarrowPrimes 31 5 m := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have test := no_slice_iff_index_six_primes (a := 2) (m := m) hp lt (by omega)
    (by decide : 31 = 6*5+1) order31 (by decide) (by decide)
  simpa only [show (2 : ℕ)^2 = 4 by decide] using test

private theorem order223 : IsPrimitiveRoot (2 : ZMod 223) 37 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel)
  have e : ∀ i : Fin 37, 0 < i.val → (2 : ZMod 223)^i.val ≠ 1 := by decide +kernel
  exact fun i hi lt => e ⟨i,lt⟩ hi

/-- The same six-class structure at a larger shift. -/
theorem shift_223_iff {p m : ℕ} (hp : p.Prime) (lt : 223 < p) (eq : 2^20*m = p+223) :
    Slice p (2^18*m) ↔ (∃ r, r ∣ m ∧ ¬CubeClass ((r : ZMod 223)^37)) ∧
      (∃ s, s ∣ m ∧ ¬NarrowClass ((s : ZMod 223)^37)) := by
  let _ : Fact (Nat.Prime 223) := ⟨by decide +kernel⟩
  have split : 4*(2^18*m) = p+223 := by
    rw [← mul_assoc,show (4 : ℕ)*2^18=2^20 by decide]
    exact eq
  exact index_six_iff hp lt split (by decide : 223 = 6*37+1) order223 (by decide) (by decide)

end ErdosStraus
