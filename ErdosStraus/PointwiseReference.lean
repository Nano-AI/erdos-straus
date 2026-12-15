module

public import ErdosStraus.PointwiseArea
public import ErdosStraus.PointwiseShort
public import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-!
Choose one reference pair per pattern, value of a and dyadic y interval.
The choice minimizes an injective pairing of two natural numbers. Only
uniqueness of its two indices matters for decoding.
-/
public section
noncomputable section
namespace ErdosStraus.Pointwise
variable {m n R : ℕ} {r s : Row m n}

theorem Pattern.refl (r : Row m n) : Pattern r r := ⟨rfl,rfl,rfl⟩
theorem Pattern.symm (h : Pattern r s) : Pattern s r := ⟨h.p.symm,h.t.symm,h.w.symm⟩
theorem Pattern.trans {t : Row m n} (h : Pattern r s) (k : Pattern s t) : Pattern r t :=
  ⟨h.p.trans k.p,h.t.trans k.t,h.w.trans k.w⟩

def Reference (R : ℕ) {r : Row m n} (i : Indices r) : Prop :=
  ∀ (s : Row m n) (i' : Indices s), Large R i' → Pattern r s → r.a = s.a →
    Nat.log 2 i.y = Nat.log 2 i'.y → Nat.pair i.y i.z ≤ Nat.pair i'.y i'.z

theorem Reference.unique {i : Indices r} {i' : Indices s}
    (p : Reference R i) (p' : Reference R i') (h : Large R i) (h' : Large R i')
    (e : Pattern r s) (a : r.a = s.a) (l : Nat.log 2 i.y = Nat.log 2 i'.y) :
    i.y = i'.y ∧ i.z = i'.z :=
  Nat.pair_eq_pair.mp (le_antisymm (p s i' h' e a l) (p' r i h e.symm a.symm l.symm))

structure Comparison (R : ℕ) {r : Row m n} (i : Indices r) where
  base : Row m n
  idx : Indices base
  j : ℤ
  l : ℤ
  step : Steps i idx j l
  sameLog : Nat.log 2 i.y = Nat.log 2 idx.y
  big : Large R i
  first : Large R idx
  refPair : Reference R idx

theorem Large.comparison {i : Indices r} (h : Large R i) : Nonempty (Comparison R i) := by
  classical
  let P := fun k => ∃ (s : Row m n) (i' : Indices s), Large R i' ∧ Pattern r s ∧
    r.a = s.a ∧ Nat.log 2 i.y = Nat.log 2 i'.y ∧ Nat.pair i'.y i'.z = k
  have e : ∃ k, P k := ⟨_,r,i,h,Pattern.refl r,rfl,rfl,rfl⟩
  obtain ⟨s,i',h',u,a,l,b⟩ := Nat.find_spec e
  obtain ⟨j,k,step⟩ := u.steps a i i'
  refine ⟨⟨s,i',j,k,step,l,h,h',?_⟩⟩
  intro t i'' h'' v a' l'
  rw [b]
  exact Nat.find_min' e ⟨t,i'',h'',u.trans v,a.trans a',l.trans l',rfl⟩

abbrev Signs := Bool × Bool

namespace Comparison
variable {i : Indices r} (d : Comparison R i)

@[expose] def value := determinant r d.j d.l
@[expose] def signs : Signs := (decide (d.j < 0),decide (d.l < 0))
@[expose] def size := (d.j.natAbs+1)*(d.l.natAbs+1)
@[expose] def key : Key := (d.size,rank d.size (d.j.natAbs+1),rank d.value.natAbs r.a)

theorem positive : 0 < d.size := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
theorem divides : d.j.natAbs+1 ∣ d.size := dvd_mul_right _ _
theorem size_le : d.size ≤ R := d.step.volume d.big d.first d.sameLog

theorem key_mem (e : d.value ≠ 0) : d.key ∈ keys n R := by
  have ht : R ≤ height n :=
    d.big.ac.le.trans (r.ac_le.trans ((three_le_eighteen n).trans (height_mono n)))
  exact mem_keys.mpr ⟨d.size_le,rank_lt d.divides d.positive (d.size_le.trans ht),
    rank_lt d.step.determinant_dvd (Int.natAbs_pos.mpr e) d.step.determinant_le⟩

theorem zero_reference (h : d.value = 0) : Reference R i := by
  obtain ⟨j,l⟩ := d.step.zero d.big d.first h
  have Y := d.step.y
  have Z := d.step.z
  rw [j,mul_zero] at Z
  rw [l,mul_zero] at Y
  have ey : i.y = d.idx.y := by omega
  have ez : i.z = d.idx.z := by omega
  intro t v hv p a k
  rw [ey,ez]
  exact d.refPair t v hv (d.step.pattern.symm.trans p) (d.step.a.symm.trans a)
    (d.sameLog.symm.trans k)

private theorem signed {j k : ℤ} (x : j.natAbs = k.natAbs)
    (y : decide (j < 0) = decide (k < 0)) : j = k := by
  have : j < 0 ↔ k < 0 := by
    by_cases a : j < 0 <;> by_cases b : k < 0 <;> simp_all
    omega
  omega

variable {i' : Indices s} (d' : Comparison R i')

theorem recover (p : Pattern r s) (l : Nat.log 2 i.y = Nat.log 2 i'.y)
    (v : d.value ≠ 0) (sg : d.signs = d'.signs) (k : d.key = d'.key) :
    r.denoms = s.denoms := by
  simp only [key,Prod.mk.injEq] at k
  simp only [signs,Prod.mk.injEq] at sg
  have j0 : d.j.natAbs+1 = d'.j.natAbs+1 := rank_inj d.divides
    (by rw [k.1]; exact d'.divides) d.positive (k.2.1.trans (by rw [k.1]))
  have l0 : d.l.natAbs+1 = d'.l.natAbs+1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d.j.natAbs)
    exact k.1.trans (by unfold size; rw [← j0])
  have hj := signed (Nat.succ.inj j0) sg.1
  have hl := signed (Nat.succ.inj l0) sg.2
  have val : d.value = d'.value := by
    unfold value determinant
    rw [p.p,p.w,p.u,p.q,hj,hl]
  have a : r.a = s.a :=
    rank_inj (N := d.value.natAbs) d.step.determinant_dvd
      (by rw [val]; exact d'.step.determinant_dvd) (Int.natAbs_pos.mpr v)
      (k.2.2.trans (by rw [val]))
  have pair := d.refPair.unique d'.refPair d.first d'.first
    (d.step.pattern.symm.trans (p.trans d'.step.pattern))
    (d.step.a.symm.trans (a.trans d'.step.a))
    (d.sameLog.symm.trans (l.trans d'.sameLog))
  have Y := d.step.y
  have Z := d.step.z
  rw [pair.1,a,hl,← d'.step.y] at Y
  rw [pair.2,a,hj,← d'.step.z] at Z
  exact p.recoverAYZ i i' a (by omega) (by omega)

end Comparison
end ErdosStraus.Pointwise
