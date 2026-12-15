module

public import ErdosStraus.PrimePairs

/-! Finite unions and comparison for sets of relative prime density zero. -/
public section
noncomputable section
namespace ErdosStraus
open Finset Filter
open scoped Topology

@[expose] def PrimeRare (P : ℕ → Prop) :=
  Tendsto (fun H => proportion (Nat.primesLE H) P) atTop (𝓝 0)

theorem PrimeRare.cover {P Q R : ℕ → Prop} (q : PrimeRare Q) (r : PrimeRare R)
    (h : ∀ p, p.Prime → P p → Q p ∨ R p) : PrimeRare P := by
  unfold PrimeRare at *
  have lim := q.add r
  rw [zero_add] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => proportion_nonneg _ _) fun _ =>
      proportion_cover fun p hp => h p (Nat.mem_primesLE.mp hp).2

theorem PrimeRare.finite_union {ι : Type*} (F : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ r ∈ F, PrimeRare (P r)) : PrimeRare (fun p => ∃ r ∈ F, P r p) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    unfold PrimeRare
    simpa only [notMem_empty,false_and,exists_false,proportion,filter_false,
      card_empty,Nat.cast_zero,zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  | @insert a F _ ih =>
    refine PrimeRare.cover (h a (mem_insert_self _ _))
      (ih (fun b hb => h b (mem_insert_of_mem hb))) ?_
    rintro p _ ⟨r,mem,f⟩
    rcases mem_insert.mp mem with rfl | m
    · exact Or.inl f
    · exact Or.inr ⟨r,m,f⟩

theorem PrimeRare.subset {P Q : ℕ → Prop} (q : PrimeRare Q)
    (h : ∀ p, p.Prime → P p → Q p) : PrimeRare P :=
  PrimeRare.cover q q fun p hp e => .inl (h p hp e)

end ErdosStraus
