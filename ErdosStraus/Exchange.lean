module

public import ErdosStraus.PointwiseExistence

/-!
A move between representations of 1/p keeps one denominator fixed.
Vertices are sorted triples, including repetitions. We allow a move
from a vertex to itself, which does not change reachability.
-/
public section
namespace ErdosStraus.Exchange
open ErdosStraus.Pointwise
variable {p a b c : ℕ} {v w : Triple}

@[expose] def Root (p : ℕ) (v : Triple) : Prop :=
  v = (2*p,3*p,6*p) ∨ v = (2*p,4*p,4*p) ∨ v = (3*p,3*p,3*p)

@[expose] def Entry (a : ℕ) (v : Triple) : Prop :=
  a = v.1 ∨ a = v.2.1 ∨ a = v.2.2

@[expose] def Shares (v w : Triple) : Prop :=
  Entry v.1 w ∨ Entry v.2.1 w ∨ Entry v.2.2 w

@[expose] def Target (v : Triple) : Prop := 4 ∣ v.1 ∧ 4 ∣ v.2.1 ∧ 4 ∣ v.2.2

/-- Finite reachability, with no a priori bound on the number of steps. -/
inductive Reached (p : ℕ) : Triple → Prop
  | start {v : Triple} (root : Root p v) : Reached p v
  | step {v w : Triple} (prev : Reached p v) (valid : w ∈ solutions 1 p)
      (shared : Shares v w) : Reached p w

theorem Reached.valid (hp : 0 < p) (r : Reached p v) : v ∈ solutions 1 p := by
  cases r with
  | start h =>
    rcases h with rfl | rfl | rfl <;>
      simp only [solutions,Set.mem_ofPred_eq] <;>
      exact ⟨by omega,by omega,by omega,by ring⟩
  | step _ h _ => exact h

theorem solvable_iff_target (hp : 0 < p) :
    Solvable p ↔ ∃ v ∈ solutions 1 p, Target v := by
  rw [solvable_iff_common_four hp]
  simp only [Target,Nat.dvd_gcd_iff]

/-- Insert an entry in a pair which is already sorted. -/
@[expose] def insertEntry (a b c : ℕ) : Triple :=
  if a ≤ b then (a,b,c) else if a ≤ c then (b,a,c) else (b,c,a)

/-- A certificate for one retained denominator must cover every pair. -/
@[expose] def ClosedAt (p : ℕ) (vs : List Triple) (a : ℕ) : Prop :=
  ∀ b c : ℕ, 0 < b → b ≤ c → a*b*c = p*(b*c+a*c+a*b) → insertEntry a b c ∈ vs

theorem closed_mem {vs : List Triple} (h : ClosedAt p vs a)
    (valid : v ∈ solutions 1 p) (e : Entry a v) : v ∈ vs := by
  obtain ⟨x,y,z⟩ := v
  simp only [solutions,Set.mem_ofPred_eq,one_mul] at valid
  obtain ⟨hx,xy,yz,eq⟩ := valid
  have hy := hx.trans_le xy
  have xz := xy.trans yz
  rcases e with ha | ha | ha <;> subst a
  · simpa only [insertEntry,ite_eq_left xy] using h y z hy yz eq
  · have m := h x z hx xz (by
      change y*x*z = p*(x*z+y*z+y*x)
      rw [mul_comm y x,eq]; ring)
    change insertEntry y x z ∈ vs at m
    by_cases g : y ≤ x
    · have := le_antisymm xy g
      subst y
      simpa only [insertEntry,ite_eq_left le_rfl] using m
    · simpa only [insertEntry,ite_eq_right g,ite_eq_left yz] using m
  · have m := h x y hx xy (by
      change z*x*y = p*(x*y+z*y+z*x)
      rw [show z*x*y=x*y*z by ring,eq]; ring)
    change insertEntry z x y ∈ vs at m
    by_cases g : z ≤ x
    · have xeq := le_antisymm xz g
      have yeq := le_antisymm yz (g.trans xy)
      subst z
      subst y
      simpa only [insertEntry,ite_eq_left le_rfl] using m
    by_cases k : z ≤ y
    · have := le_antisymm yz k
      subst z
      simpa only [insertEntry,ite_eq_right g,ite_eq_left le_rfl] using m
    · simpa only [insertEntry,ite_eq_right g,ite_eq_right k] using m

/-- A backwards list. Each entry must be a root or meet a later entry. -/
@[expose] def grows (p : ℕ) : List Triple → Bool
  | [] => true
  | v::vs =>
    decide (0 < v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ v.2.2 ∧
      v.1*v.2.1*v.2.2 = p*(v.2.1*v.2.2+v.1*v.2.2+v.1*v.2.1)) &&
    (decide (v = (2*p,3*p,6*p) ∨ v = (2*p,4*p,4*p) ∨ v = (3*p,3*p,3*p)) ||
      vs.any (fun w => decide (w.1 = v.1 ∨ w.1 = v.2.1 ∨ w.1 = v.2.2) ||
        decide (w.2.1 = v.1 ∨ w.2.1 = v.2.1 ∨ w.2.1 = v.2.2) ||
        decide (w.2.2 = v.1 ∨ w.2.2 = v.2.1 ∨ w.2.2 = v.2.2))) &&
    grows p vs

theorem grows_sound {vs : List Triple} (h : grows p vs = true) (mem : v ∈ vs) :
    Reached p v := by
  induction vs generalizing v with
  | nil => simp at mem
  | cons w ws ih =>
    rw [grows,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    obtain ⟨⟨ok,prev⟩,rest⟩ := h
    rcases List.mem_cons.mp mem with rfl | m
    · rcases prev with root | other
      · rw [decide_eq_true_eq] at root
        exact .start root
      · obtain ⟨u,mu,meet⟩ := List.any_eq_true.mp other
        refine .step (ih rest mu) ?_ ?_
        · simpa only [solutions,Set.mem_ofPred_eq,one_mul] using ok
        · simpa only [Shares,Entry,Bool.or_eq_true,decide_eq_true_eq,or_assoc] using meet
    · exact ih rest m

/-- A certificate of the full connected part containing the roots.
The containment direction alone is enough to exclude every length. -/
theorem component {vs : List Triple} {ds : List ℕ}
    (init : (2*p,3*p,6*p) ∈ vs ∧ (2*p,4*p,4*p) ∈ vs ∧ (3*p,3*p,3*p) ∈ vs)
    (ok : grows p vs = true)
    (cover : ∀ v ∈ vs, v.1 ∈ ds ∧ v.2.1 ∈ ds ∧ v.2.2 ∈ ds)
    (closed : ∀ a ∈ ds, ClosedAt p vs a) :
    Reached p v ↔ v ∈ vs := by
  refine ⟨?_,grows_sound ok⟩
  intro h
  induction h with
  | start r =>
    rcases r with rfl | rfl | rfl
    · exact init.1
    · exact init.2.1
    · exact init.2.2
  | step prev valid shared ih =>
    obtain ⟨a,b,c⟩ := cover _ ih
    rcases shared with e | e | e
    · exact closed_mem (closed _ a) valid e
    · exact closed_mem (closed _ b) valid e
    · exact closed_mem (closed _ c) valid e

end ErdosStraus.Exchange
