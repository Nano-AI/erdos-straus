module

public import ErdosStraus.TowerUnique
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Choose

/-!
A finite sufficient condition for simultaneous solutions at infinitely
many exponents. The condition asks for divisors in each reduced residue
class, independently of the number of powers.
-/
public section
namespace ErdosStraus.Tower
variable {p L v m X Y M K : ℕ}

@[expose] def Supply (p L v K X : ℕ) : Prop :=
  ∃ q : Fin K → ℕ, Function.Injective q ∧ ∀ i, Admissible p L v X (q i)

theorem Supply.congr (s : Supply p L v K X) (h : Y ≡ X [MOD v*L]) : Supply p L v K Y := by
  obtain ⟨q,inj,ok⟩ := s
  refine ⟨q,inj,fun i => ?_⟩
  obtain ⟨lo,hi,d,r,a⟩ := ok i
  exact ⟨lo,hi,d,((h.add_right (q i)).dvd_iff (dvd_refl _)).mpr r,a⟩

private theorem choose_rows (hp : p.Prime) (hl : 0 < L) (hv : L < v) {n : ℕ} (hn : 0 < n)
    (s : Supply p L v K (base p n)) :
    ∃ d : Fin K → Choice p L v n, Function.Injective (fun i => (d i).q) := by
  obtain ⟨q,inj,h⟩ := s
  choose u hu using (fun i => (h i).2.2.1)
  exact ⟨fun i => ⟨q i,u i,hp,hl,hv,hn,h i,(hu i).symm⟩,inj⟩

private theorem multiplier (hl : 0 < L) (div : m ∣ L) :
    0 < L/m ∧ L/m ≤ L ∧ m*(L/m) = L := by
  have e := Nat.mul_div_cancel' div
  exact ⟨Nat.pos_of_mul_pos_left (by rwa [e] : 0 < m*(L/m)),Nat.div_le_self _ _,e⟩

/-- The support may depend on the exponent, but the same primes p work
at every exponent. Each m from 1 to M divides the common numerator L. -/
theorem of_divisors (hp : p.Prime) (hl : 0 < L) (hv : L < v)
    (div : ∀ m, 0 < m → m ≤ M → m ∣ L)
    (s : ∀ n, 0 < n → Supply p L v K (base p n)) : Towers p M K := by
  choose d inj using (fun n hn => choose_rows hp hl hv hn (s n hn))
  let f (m n : ℕ) (i : Fin K) :=
    if hn : 0 < n then ((d n hn i).row.scale (L/m)) else ⟨0,0,0⟩
  refine ⟨f,?_,?_⟩
  · intro m n hm le hn i
    dsimp [f]
    rw [dite_eq_left hn]
    exact (d n hn i).represents (Nat.mul_div_cancel' (div m hm le))
  intro m n m' n' hm le hn hm' le' hn' i i' j j' eq
  dsimp [f] at eq
  rw [dite_eq_left hn,dite_eq_left hn'] at eq
  obtain ⟨ps,ls,es⟩ := multiplier hl (div m hm le)
  obtain ⟨pt,lt,et⟩ := multiplier hl (div m' hm' le')
  obtain ⟨st,h,qi,jk⟩ := (d n hn i).recover (d n' hn' i') ps ls pt lt eq
  subst n'
  have mm : m = m' := Nat.eq_of_mul_eq_mul_right ps (by rw [es,st,et])
  exact ⟨mm,rfl,inj n hn qi,jk⟩

/-- It suffices to supply every unit class modulo vL. -/
theorem of_classes (hp : p.Prime) (hl : 0 < L) (hv : L < v)
    (div : ∀ m, 0 < m → m ≤ M → m ∣ L) (co : p.Coprime (v*L))
    (s : ∀ a, a < v*L → a.Coprime (v*L) → Supply p L v K a) : Towers p M K := by
  apply of_divisors hp hl hv div
  intro n _
  let X := base p n
  have c : X.Coprime (v*L) := by
    unfold X base
    split
    · exact Nat.coprime_one_left _
    · exact co.pow_left _
  have r := Nat.mod_modEq X (v*L)
  refine (s (X%(v*L)) (Nat.mod_lt _ (Nat.mul_pos (hl.trans hv) hl)) ?_).congr r.symm
  rw [Nat.coprime_iff_gcd_eq_one,r.gcd_eq,c.gcd_eq_one]

end ErdosStraus.Tower
