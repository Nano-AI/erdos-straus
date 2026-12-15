module

public import ErdosStraus.MixedSearch
import Mathlib.Tactic.NormNum.Prime

/-!
For 2521 the products 58 and 29 work separately. In fact there
is no product that works for both placements, even if one permits
different factorizations. This is a finite illustration of the
distinction between solvability and the extra sharing condition.
-/
public section
namespace ErdosStraus.Mixed.Example
open Placement
open scoped NumberTheorySymbols

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem no_shared : ¬∃ t, Shared 2521 t := by
  rw [← findShared_iff (by decide : (2521+1)/3 < 29^2)]
  decide +kernel

theorem separate : Nat.Prime 2521 ∧ 2521%840 = 1 ∧ Solvable 2521 ∧
    Shape 1 2 29 ∧ Hit 4 2521 1 1 2 29 ∧
    Shape 2 1 29 ∧ Hit 4 1 2521 2 1 29 ∧ ¬∃ t, Shared 2521 t := by
  have hp : Nat.Prime 2521 := by norm_num
  have s : Shape 1 2 29 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have hit : Hit 4 2521 1 1 2 29 := by unfold Hit; decide
  exact ⟨hp,by decide,(either_iff hp (by decide)).mpr ⟨1,2,29,s,.inl hit⟩,
    s,hit,⟨by decide,by decide,by decide,by decide,by decide⟩,by unfold Hit; decide,no_shared⟩

end ErdosStraus.Mixed.Example
