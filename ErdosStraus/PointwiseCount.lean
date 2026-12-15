module

public import ErdosStraus.PointwiseReference
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite encoding of all sorted solutions, with no search limit.
The cardinality of the code space gives the pointwise square-root bound
up to six powers of the divisor envelope at 36*n^5.
-/
public section
noncomputable section
namespace ErdosStraus.Pointwise
open Finset
variable {m n R : ℕ} {r s : Row m n}

abbrev Triple := ℕ × ℕ × ℕ

/-- All triples of positive denominators in nondecreasing order. -/
@[expose] def solutions (m n : ℕ) : Set Triple :=
  {v | 0 < v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ v.2.2 ∧
    m*v.1*v.2.1*v.2.2 = n*(v.2.1*v.2.2+v.1*v.2.2+v.1*v.2.1)}

@[expose] def count (m n : ℕ) := (solutions m n).ncard

/-- All three pattern entries, then a case number, two sign bits, a
dyadic exponent and a key. -/
abbrev Code := ℕ × ℕ × ℕ × ℕ × Signs × ℕ × Key

@[expose] def codes (n R : ℕ) : Finset Code :=
  n.divisors ×ˢ n.divisors ×ˢ n.divisors ×ˢ range 7 ×ˢ
    (univ : Finset Signs) ×ˢ range (envelope (height n)) ×ˢ keys n R

theorem codes_card (n R : ℕ) :
    (codes n R).card = 28*(R+1)*n.divisors.card^3*envelope (height n)^3 := by
  simp only [codes,keys,card_product,card_range,card_univ,Signs,Fintype.card_prod,Fintype.card_bool]
  ring

/-- The case number distinguishes the five short indices, a reference
pair and a nonzero difference. Several cases may apply to one solution. -/
inductive Label (R : ℕ) {r : Row m n} (i : Indices r) (sg : Signs) (L : ℕ) (k : Key) :
    ℕ → Prop where
  | y (e : k = i.yKey) : Label R i sg L k 0
  | z (e : k = i.zKey) : Label R i sg L k 1
  | ac (e : k = r.acKey) : Label R i sg L k 2
  | bc (e : k = r.bcKey) : Label R i sg L k 3
  | cd (e : k = r.cdKey) : Label R i sg L k 4
  | base (e : k = (r.a,0,0)) (l : L = Nat.log 2 i.y)
      (h : Large R i) (b : Reference R i) : Label R i sg L k 5
  | diff (d : Comparison R i) (v : d.value ≠ 0) (e : k = d.key)
      (l : L = Nat.log 2 i.y) (g : sg = d.signs) : Label R i sg L k 6

theorem Label.unique {i : Indices r} {i' : Indices s} {sg : Signs} {L id : ℕ} {k : Key}
    (p : Pattern r s) (a : Label R i sg L k id) (b : Label R i' sg L k id) :
    r.denoms = s.denoms := by
  cases a with
  | y e => cases b with | y f => exact p.yKey_inj (e.symm.trans f)
  | z e => cases b with | z f => exact p.zKey_inj (e.symm.trans f)
  | ac e => cases b with | ac f => exact p.acKey_inj (e.symm.trans f)
  | bc e => cases b with | bc f => exact p.bcKey_inj (e.symm.trans f)
  | cd e => cases b with | cd f => exact p.cdKey_inj i i' (e.symm.trans f)
  | base e l h u =>
    cases b with
    | base f l' h' u' =>
      have a := congrArg Prod.fst (e.symm.trans f)
      have t := Reference.unique u u' h h' p a (l.symm.trans l')
      exact p.recoverAYZ i i' a t.1 t.2
  | diff d v e l g =>
    cases b with
    | diff d' _ f l' g' =>
      exact d.recover d' p (l.symm.trans l') v (g.symm.trans g') (e.symm.trans f)

theorem label_exists (i : Indices r)
    (bound : 32*n ≤ m*R^2 ∨ 12*n^2 ≤ m^3*R^3 ∨ 36*n^3 ≤ m^4*R^5) :
    ∃ (id : ℕ) (sg : Signs) (L : ℕ) (k : Key),
      id < 7 ∧ L < envelope (height n) ∧ k ∈ keys n R ∧ Label R i sg L k id := by
  have log : Nat.log 2 i.y < envelope (height n) :=
    log_le_envelope i.hy (i.y_le.trans (height_mono n))
  have pos : 0 < envelope (height n) := lt_of_le_of_lt (Nat.zero_le _) log
  by_cases y : i.y ≤ m*R
  · exact ⟨0,(false,false),0,_,by decide,pos,i.yKey_mem y,.y rfl⟩
  by_cases z : i.z ≤ m*R
  · exact ⟨1,(false,false),0,_,by decide,pos,i.zKey_mem z,.z rfl⟩
  by_cases ac : r.a*r.c ≤ R
  · exact ⟨2,(false,false),0,_,by decide,pos,r.acKey_mem ac,.ac rfl⟩
  by_cases bc : r.b*r.c ≤ R
  · exact ⟨3,(false,false),0,_,by decide,pos,r.bcKey_mem bc,.bc rfl⟩
  by_cases cd : r.c*r.d ≤ R
  · exact ⟨4,(false,false),0,_,by decide,pos,r.cdKey_mem cd,.cd rfl⟩
  have size : 32*n ≤ m*R^2 := bound.resolve_right fun b =>
    (i.cutoff R b).elim y (fun t => t.elim z (fun u => u.elim ac cd))
  have h : Large R i := ⟨size,lt_of_not_ge y,lt_of_not_ge z,lt_of_not_ge ac,
    lt_of_not_ge cd,lt_of_not_ge bc⟩
  obtain ⟨d⟩ := h.comparison
  by_cases v : d.value = 0
  · exact ⟨5,(false,false),_,(r.a,0,0),by decide,log,mem_keys.mpr ⟨h.a_le,pos,pos⟩,
      .base rfl rfl h (d.zero_reference v)⟩
  · exact ⟨6,d.signs,_,d.key,by decide,log,d.key_mem v,.diff d v rfl rfl rfl⟩

def Records (m n R : ℕ) (t : Triple) (c : Code) : Prop :=
  ∃ (r : Row m n) (i : Indices r), r.denoms = t ∧ r.P₁ = c.1 ∧ r.P₂ = c.2.1 ∧
    r.P₃ = c.2.2.1 ∧ Label R i c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 c.2.2.2.1

theorem Records.unique {x y : Triple} {c : Code}
    (a : Records m n R x c) (b : Records m n R y c) : x = y := by
  obtain ⟨r,i,ex,p,q,w,u⟩ := a
  obtain ⟨s,i',ey,p',q',w',v⟩ := b
  exact ex.symm.trans ((Label.unique ⟨p.trans p'.symm,q.trans q'.symm,w.trans w'.symm⟩ u v).trans ey)

theorem records_exists (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    (bound : 32*n ≤ m*R^2 ∨ 12*n^2 ≤ m^3*R^3 ∨ 36*n^3 ≤ m^4*R^5)
    (t : Triple) (ht : t ∈ solutions m n) : ∃ c ∈ codes n R, Records m n R t c := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨hx,hxy,hyz,e⟩ := ht
  obtain ⟨r,f⟩ := exists_row hm hn co hx hxy hyz e
  obtain ⟨i⟩ := r.has_indices
  obtain ⟨id,sg,L,k,j,l,u,v⟩ := label_exists i bound
  refine ⟨(r.P₁,r.P₂,r.P₃,id,sg,L,k),?_,r,i,f,rfl,rfl,rfl,v⟩
  simp only [codes,mem_product,mem_univ,mem_range,Nat.mem_divisors]
  exact ⟨⟨r.div₁,hn.ne'⟩,⟨r.div₂,hn.ne'⟩,⟨r.div₃,hn.ne'⟩,j,trivial,l,u⟩

/-- A finite upper bound using any of three integer cutoffs. -/
theorem count_le (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    (bound : 32*n ≤ m*R^2 ∨ 12*n^2 ≤ m^3*R^3 ∨ 36*n^3 ≤ m^4*R^5) :
    (solutions m n).Finite ∧ count m n ≤ 28*(R+1)*n.divisors.card^3*envelope (height n)^3 := by
  classical
  choose! f hf he using records_exists hm hn co bound
  have inj : Set.InjOn f (solutions m n) := by
    intro x hx y hy e
    apply Records.unique (he x hx)
    rw [e]
    exact he y hy
  have maps : Set.MapsTo f (solutions m n) (↑(codes n R) : Set Code) := hf
  refine ⟨Set.Finite.of_injOn maps inj (codes n R).finite_toSet,?_⟩
  rw [← codes_card,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn f maps inj (codes n R).finite_toSet

end ErdosStraus.Pointwise
