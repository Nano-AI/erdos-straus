module

public import ErdosStraus.FlipData
public import ErdosStraus.FlipAll
public import ErdosStraus.MixedAtom

/-!
Two different exclusions. At 317209 a target cannot change type by
flipping one coefficient while keeping the second quotient a multiple
of four. At 738499129 all five alternatives fail even integrality.
Each example still has disjoint solutions in both types.
-/
public section
namespace ErdosStraus.Flip.Example
open Mixed

@[expose] def Both (p t u : ℕ) : Prop :=
  ∃ x y, Realizes p t true x ∧ Realizes p u false y ∧
    Function.Injective x.entry ∧ Function.Injective y.entry ∧
    ∀ i j, x.entry i ≠ y.entry j

theorem small : Nat.Prime 317209 ∧ 317209%840 = 529 ∧ Both 317209 85 1254 ∧
    ¬Exists 4 317209 ∧ WeakExists 317209 := by
  have ht : Placement.Shape 2 17 5 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ho : Placement.Shape 1 38 33 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  refine ⟨Cert.strong.1,by decide,?_,Cert.strong.2,
    ⟨8,1,2887,⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
      .inr (by decide)⟩⟩
  refine ⟨⟨79305,9330,31722⟩,⟨5630460,148170,170620⟩,⟨⟨933,2,17,5,by decide,ht,rfl,rfl⟩,
    ?_,fun _ => Placement.two_rep (by decide) ht (g := 933) (by decide) (by decide),
    fun h => False.elim (by contradiction)⟩,⟨⟨4490,1,38,33,by decide,ho,rfl,rfl⟩,
    ?_,fun h => False.elim (by contradiction),
    fun _ => Placement.one_rep (by decide) ho (g := 4490) (by decide) (by decide)⟩,?_,?_,?_⟩
  · intro i; cases i <;> decide
  · intro i; cases i <;> decide
  · intro i j; cases i <;> cases j <;> decide
  · intro i j; cases i <;> cases j <;> decide
  · intro i j; cases i <;> cases j <;> decide

theorem isolated : Nat.Prime 738499129 ∧ 738499129%840 = 529 ∧
    Both 738499129 415 94 ∧ Rigid 738499129 := by
  have ht : Placement.Shape 8 5 83 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ho : Placement.Shape 7 2 47 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  refine ⟨Cert.integral.1,by decide,?_,rigid (by decide) Cert.integral.2⟩
  refine ⟨⟨184624785,295399656,17795160⟩,⟨1292373476,4523307166,192481156⟩,
    ⟨⟨444879,8,5,83,by decide,ht,rfl,rfl⟩,?_,
    fun _ => Placement.two_rep (by decide) ht (g := 444879) (by decide) (by decide),
    fun h => False.elim (by contradiction)⟩,
    ⟨⟨13748654,7,2,47,by decide,ho,rfl,rfl⟩,?_,fun h => False.elim (by contradiction),
    fun _ => Placement.one_rep (by decide) ho (g := 13748654) (by decide) (by decide)⟩,?_,?_,?_⟩
  · intro i; cases i <;> decide
  · intro i; cases i <;> decide
  · intro i j; cases i <;> cases j <;> decide
  · intro i j; cases i <;> cases j <;> decide
  · intro i j; cases i <;> cases j <;> decide

/-- Even allowing arbitrary common factors on the labels cannot yield
a second integral choice at any target. -/
theorem isolated_all : AllRigid 738499129 :=
  isolated.2.2.2.all isolated.1

end ErdosStraus.Flip.Example
