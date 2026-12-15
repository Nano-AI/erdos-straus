module

public import ErdosStraus.MixedPattern
import ErdosStraus.CheckRound
import Mathlib.Tactic.NormNum.Prime

/-!
Four primes in the same residue class modulo 840. Each realizes a
different outcome at the same product t = 41 · 281 · 2297. The
negative assertions cover every coprime factorization of that t.
-/
public section
namespace ErdosStraus.Mixed.Example
open ErdosStraus.CheckRound

set_option maxHeartbeats 2000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p281 : Nat.Prime 281 := by norm_num
private theorem p2297 : Nat.Prime 2297 :=
  lucas 5 [(2, 3), (7, 1), (41, 1)]
    ⟨p2,p7,p41,trivial⟩ (by decide +kernel)
private theorem p44459078161 : Nat.Prime 44459078161 :=
  lucas 19 [(2, 4), (3, 1), (5, 1), (7, 1), (41, 1), (281, 1), (2297, 1)]
    ⟨p2,p3,p5,p7,p41,p281,p2297,trivial⟩ (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p26489 : Nat.Prime 26489 :=
  lucas 3 [(2, 3), (7, 1), (11, 1), (43, 1)]
    ⟨p2,p7,p11,p43,trivial⟩ (by decide +kernel)
private theorem p75474577921 : Nat.Prime 75474577921 :=
  lucas 11 [(2, 9), (3, 1), (5, 1), (7, 1), (53, 1), (26489, 1)]
    ⟨p2,p3,p5,p7,p53,p26489,trivial⟩ (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p1373 : Nat.Prime 1373 :=
  lucas 2 [(2, 2), (7, 3)]
    ⟨p2,p7,trivial⟩ (by decide +kernel)
private theorem p74143 : Nat.Prime 74143 :=
  lucas 5 [(2, 1), (3, 3), (1373, 1)]
    ⟨p2,p3,p1373,trivial⟩ (by decide +kernel)
private theorem p10338499921 : Nat.Prime 10338499921 :=
  lucas 11 [(2, 4), (3, 1), (5, 1), (7, 1), (83, 1), (74143, 1)]
    ⟨p2,p3,p5,p7,p83,p74143,trivial⟩ (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p5581 : Nat.Prime 5581 :=
  lucas 6 [(2, 2), (3, 2), (5, 1), (31, 1)]
    ⟨p2,p3,p5,p31,trivial⟩ (by decide +kernel)
private theorem p424157 : Nat.Prime 424157 :=
  lucas 2 [(2, 2), (19, 1), (5581, 1)]
    ⟨p2,p19,p5581,trivial⟩ (by decide +kernel)
private theorem p14607967081 : Nat.Prime 14607967081 :=
  lucas 13 [(2, 3), (3, 1), (5, 1), (7, 1), (41, 1), (424157, 1)]
    ⟨p2,p3,p5,p7,p41,p424157,trivial⟩ (by decide +kernel)

@[expose] def Outcome (p : ℕ) (U V : Bool) : Prop :=
  p.Prime ∧ p%840 = 1 ∧ (p+1).Coprime 26463737 ∧
    (Two p 26463737 ↔ U = true) ∧ (One p 26463737 ↔ V = true)

private theorem at_six {p : ℕ} {U V : Bool} (hp : p.Prime)
    (r : p%840 = 1) (co : (p+1).Coprime 26463737)
    (req : Seed.Request 4 3 p U V) : Outcome p U V :=
  ⟨hp,r,co,req.exact ⟨by decide,by decide,by decide⟩ (by decide)⟩

theorem four : Outcome 44459078161 false false ∧ Outcome 75474577921 true false ∧
    Outcome 10338499921 false true ∧ Outcome 14607967081 true true := by
  refine ⟨at_six p44459078161 (by decide) (by decide) ?_,
    at_six p75474577921 (by decide) (by decide) ?_,
    at_six p10338499921 (by decide) (by decide) ?_,
    at_six p14607967081 (by decide) (by decide) ?_⟩
  all_goals unfold Seed.Request; decide

end ErdosStraus.Mixed.Example
