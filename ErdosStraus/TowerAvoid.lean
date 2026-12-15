module

public import ErdosStraus.TowerDensity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

/-!
Avoid extra entries, even if they are chosen after the prime is fixed.
At most one index must be thrown out per forbidden value, across the
entire infinite collection of exponents and all the numerators together.
-/
public section
namespace ErdosStraus.Tower
open Finset
variable {p M K N : ℕ} {F : Finset ℕ}

@[expose] def Avoiding (p M K : ℕ) (F : Finset ℕ) : Prop :=
  ∃ R : ℕ → ℕ → Fin K → Row,
    (∀ m n, 0 < m → m ≤ M → 0 < n → ∀ i, (R m n i).Represents p m n) ∧
    (∀ m n m' n', 0 < m → m ≤ M → 0 < n → 0 < m' → m' ≤ M → 0 < n' →
      ∀ i i' j j', (R m n i).entry j = (R m' n' i').entry j' →
        m = m' ∧ n = n' ∧ i = i' ∧ j = j') ∧
    ∀ m n, 0 < m → m ≤ M → 0 < n → ∀ i j, (R m n i).entry j ∉ F

theorem Avoiding.towers (h : Avoiding p M K F) : Towers p M K := by
  obtain ⟨R,s,d,_⟩ := h
  exact ⟨R,s,d⟩

/-- Erase the indices corresponding to any elements in F. -/
private theorem thin (R : Fin N → ℕ → Prop)
    (unique : ∀ i j x, R i x → R j x → i = j) (le : K + F.card ≤ N) :
    ∃ f : Fin K → Fin N, Function.Injective f ∧ ∀ i x, R (f i) x → x ∉ F := by
  classical
  let bad := (univ : Finset (Fin N)).filter fun i => ∃ x ∈ F, R i x
  have witness (i : Fin N) (hi : i ∈ bad) : ∃ x ∈ F, R i x := (mem_filter.mp hi).2
  choose! g hg r using witness
  have count : bad.card ≤ F.card := card_le_card_of_injOn g (fun i hi => hg i hi)
    (fun i hi j hj e => unique i j _ (r i hi) (by rw [e]; exact r j hj))
  let good := (univ : Finset (Fin N)) \ bad
  have enough : K ≤ good.card := by
    refine le_trans ?_ (le_card_sdiff bad univ)
    rw [card_univ,Fintype.card_fin]; omega
  let f (i : Fin K) := good.equivFin.symm (Fin.castLE enough i)
  refine ⟨fun i => (f i).val,?_,?_⟩
  · intro i j eq
    have e : f i = f j := Subtype.ext eq
    exact Fin.ext (congrArg (@Fin.val good.card) (good.equivFin.symm.injective e))
  · intro i x hx hF
    exact (mem_sdiff.mp (f i).property).2 (mem_filter.mpr ⟨mem_univ _,x,hF,hx⟩)

theorem Towers.avoid (tower : Towers p M N) (le : K+F.card ≤ N) : Avoiding p M K F := by
  obtain ⟨R,s,d⟩ := tower
  let r (i : Fin N) (x : ℕ) := ∃ m n j, 0 < m ∧ m ≤ M ∧ 0 < n ∧ (R m n i).entry j = x
  have unique (i i' : Fin N) (x : ℕ) (h : r i x) (h' : r i' x) : i = i' := by
    obtain ⟨m,n,j,pm,lm,pn,e⟩ := h
    obtain ⟨m',n',j',pm',lm',pn',e'⟩ := h'
    exact (d m n m' n' pm lm pn pm' lm' pn' i i' j j' (e.trans e'.symm)).2.2.1
  obtain ⟨f,inj,ok⟩ := thin r unique le
  refine ⟨fun m n i => R m n (f i),fun m n hm lm hn i => s m n hm lm hn (f i),?_,?_⟩
  · intro m n m' n' hm lm hn hm' lm' hn' i i' j j' eq
    obtain ⟨e,g,h,k⟩ := d m n m' n' hm lm hn hm' lm' hn' (f i) (f i') j j' eq
    exact ⟨e,g,inj h,k⟩
  · intro m n hm lm hn i j
    exact ok i _ ⟨m,n,j,hm,lm,hn,rfl⟩

end ErdosStraus.Tower
