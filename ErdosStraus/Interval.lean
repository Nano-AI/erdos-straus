module

public import ErdosStraus.IntervalProduct
public import ErdosStraus.IntervalSplit
public import ErdosStraus.Reduction
import ErdosStraus.Exhaustive
import ErdosStraus.Depth

/-! All sorted solutions at an eligible prime, parametrized by the marks of
the interval sieve. There is no lower bound on the number of marks here. -/
public section
namespace ErdosStraus.Batch

/-- Allowing equality in the order makes the correspondence apply to the
classical conjecture. For these primes strict order is automatic. -/
@[expose] def Sorted (p x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4*x*y*z = p*(y*z+x*z+x*y)

abbrev Triples (p : ℕ) := {t : ℕ × ℕ × ℕ // Sorted p t.1 t.2.1 t.2.2}
abbrev Typed (p : ℕ) :=
  {t : ℕ × ℕ × ℕ // TypeITriple p t.1 t.2.1 t.2.2} ⊕
  {t : ℕ × ℕ × ℕ // TypeIITriple p t.1 t.2.1 t.2.2}

private def forgetType {p : ℕ} : Typed p → Triples p
  | .inl ⟨t,hx,xy,yz,eq,_⟩ => ⟨t,hx,xy.le,yz.le,eq⟩
  | .inr ⟨t,hx,xy,yz,eq,_⟩ => ⟨t,hx,xy.le,yz.le,eq⟩

private theorem disjoint {p : ℕ}
    (a : {t : ℕ × ℕ × ℕ // TypeITriple p t.1 t.2.1 t.2.2})
    (b : {t : ℕ × ℕ × ℕ // TypeIITriple p t.1 t.2.1 t.2.2}) :
    forgetType (.inl a) ≠ forgetType (.inr b) := by
  rintro h
  have eq : a.val = b.val := congrArg (fun t : Triples p => t.val) h
  have pa := a.property.2.2.2.2
  rw [eq] at pa
  obtain ⟨dy,dz⟩ := b.property.2.2.2.2
  rcases pa with ⟨_,no⟩|⟨no,_⟩
  · exact no dz
  · exact no dy

/-- The tags are exhaustive and disjoint. -/
noncomputable def typedEquiv {p : ℕ} (hp : p.Prime) (one : p%4 = 1) :
    Typed p ≃ Triples p := by
  refine Equiv.ofBijective forgetType ⟨?_,?_⟩
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : Triples p => t.val) h))
    · exact (disjoint a b h).elim
    · exact (disjoint b a h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : Triples p => t.val) h))
  · rintro ⟨⟨x,y,z⟩,hx,xy,yz,eq⟩
    obtain ⟨_,hi⟩ := sorted_first_bounds hp.pos hx xy yz eq
    obtain ⟨a,b⟩ := ordered_strict hp one hx xy yz eq
    have dz := carries_prime hp one hx a b (by omega) eq
    by_cases dy : p ∣ y
    · exact ⟨.inr ⟨(x,y,z),hx,a,b,eq,dy,dz⟩,rfl⟩
    · exact ⟨.inl ⟨(x,y,z),hx,a,b,eq,.inr ⟨dy,dz⟩⟩,rfl⟩

abbrev Marks (p : ℕ) :=
  {m : ProductMark // m.Valid p} ⊕ {m : SplitMark // m.Valid p}

@[expose] def index {p : ℕ} : Marks p → ℕ
  | .inl m => m.val.s
  | .inr m => m.val.s

theorem index_lt {p : ℕ} (m : Marks p) : 2*index m < p := by
  cases m with
  | inl a => exact a.property.2.2.1
  | inr b => exact b.property.2.2.1

/-- For p ≤ 2N both loops through N include every possible mark. The
lower endpoint of the interval is irrelevant to this fact. -/
noncomputable def intervalEquiv {N p : ℕ} (hp : p.Prime) (one : p%4 = 1)
    (bound : p ≤ 2*N) : {m : Marks p // index m ≤ N} ≃ Triples p := by
  let e : {m : Marks p // index m ≤ N} ≃ Marks p := {
    toFun := Subtype.val
    invFun := fun m => ⟨m,by have := index_lt m; omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  exact e.trans ((Equiv.sumCongr (productMarkEquiv hp one) (splitMarkEquiv hp one)).trans
    (typedEquiv hp one))

theorem solvable_iff_marked {N p : ℕ} (hp : p.Prime) (one : p%4 = 1)
    (bound : p ≤ 2*N) : Solvable p ↔ ∃ m : Marks p, index m ≤ N := by
  let e := intervalEquiv hp one bound
  constructor
  · intro sol
    obtain ⟨x,y,z,hx,xy,yz,eq⟩ := sorted_solution sol
    obtain ⟨m,hm⟩ := e.symm ⟨(x,y,z),hx,xy,yz,eq⟩
    exact ⟨m,hm⟩
  · rintro ⟨m,h⟩
    obtain ⟨⟨x,y,z⟩,hx,xy,yz,eq⟩ := e ⟨m,h⟩
    exact ⟨x,y,z,hx,hx.trans_le xy,(hx.trans_le xy).trans_le yz,eq⟩

/-- The remaining open coverage statement, with no numerical cutoff. -/
theorem conjecture_iff_intervals :
    Conjecture ↔ ∀ N p : ℕ, N < p → p ≤ 2*N → p.Prime → MordellClass (p%840) →
      ∃ m : Marks p, index m ≤ N := by
  rw [conjecture_iff_primes]
  constructor
  · intro all N p _ bound hp rem
    unfold MordellClass at rem
    exact (solvable_iff_marked hp (by omega) bound).mp (all p hp)
  · intro all p hp
    by_cases h : MordellClass (p%840)
    · have hm : p%4 = 1 := by unfold MordellClass at h; omega
      have := hp.two_le
      exact (solvable_iff_marked hp hm (by omega : p ≤ 2*(p-1))).mpr
        (all (p-1) p (by omega) (by omega) hp h)
    · exact solvable_outside_mordell hp h

end ErdosStraus.Batch
