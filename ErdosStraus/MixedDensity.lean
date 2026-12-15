module

public import ErdosStraus.MixedPacking
public import ErdosStraus.TowerAvoid

/-!
All the fixed patterns are compatible with the full power construction.
The successful tests use disjoint parts prime to p. The additional
representations, at every exponent, can avoid those parts and any bounded
list of extra values chosen after p is known.
-/
public section
noncomputable section
namespace ErdosStraus.Mixed.Seed
open Finset Filter
open scoped Topology
variable {p M w B K P H C J D A : ℕ} {T U V : Finset ℕ}

@[expose] def pool (T : Finset ℕ) (R : ℕ → Bool → Tower.Row) : Finset ℕ :=
  T.biUnion fun n => {(R n true).a,(R n true).b,(R n true).c,
    (R n false).a,(R n false).b,(R n false).c}

theorem mem_pool (R : ℕ → Bool → Tower.Row) {n : ℕ} (hn : n ∈ T) (v : Bool)
    (i : Tower.Column) : (R n v).entry i ∈ pool T R := by
  refine mem_biUnion.mpr ⟨n,hn,?_⟩
  cases v <;> cases i <;> simp [Tower.Row.entry]

theorem pool_size (T : Finset ℕ) (R : ℕ → Bool → Tower.Row) :
    (pool T R).card ≤ T.card*6 := card_biUnion_le_card_mul _ _ _ (fun _ _ => card_le_six)

/-- The test products are fixed. A controls the numerators and J the
additional representations at each exponent. D further forbidden values
may depend on p. -/
@[expose] def Joint (p : ℕ) (T U V : Finset ℕ) (A J D : ℕ) : Prop :=
  Pattern p T U V ∧ ∃ R, Packing p T U V R ∧ ∀ F : Finset ℕ, F.card ≤ D →
    Tower.Avoiding p A J (F ∪ pool T R)

theorem Joint.towers (j : Joint p T U V A J D) : Tower.Towers p A J := by
  obtain ⟨_,_,_,h⟩ := j
  exact (h ∅ (by simp)).towers

theorem Joint.solvable (j : Joint p T U V A J D) (four : 4 ≤ A) (one : 0 < J) :
    Solvable p := by
  simpa using j.towers.solvable four one (show 0 < 1 by decide)

theorem joint_of_towers (h : Pattern p T U V) (packed : ∃ R, Packing p T U V R)
    (tower : Tower.Towers p A (J+D+T.card*6)) : Joint p T U V A J D := by
  obtain ⟨R,r⟩ := packed
  refine ⟨h,R,r,fun F l => tower.avoid ?_⟩
  have := card_union_le F (pool T R)
  have := pool_size T R
  omega

private theorem joint_limit (pos : 0 < P) (unit : C.Coprime P)
    (all : ∀ p : ℕ, p ≡ C [MOD P] → p ≡ w [MOD M] ∧ Pattern p T U V ∧
      (p.Prime → H < p → ∃ R, Packing p T U V R)) (A J D : ℕ) :
    Tendsto (fun X => proportion (Nat.primesLE X)
      (fun p => p ≡ C [MOD P] ∧ p ≡ w [MOD M] ∧ Joint p T U V A J D))
      atTop (𝓝 (P.totient : ℝ)⁻¹) := by
  have large : Tendsto (fun X => proportion (Nat.primesLE X)
      (fun p => p ≡ C [MOD P] ∧ H < p)) atTop (𝓝 (P.totient : ℝ)⁻¹) := by
    apply prime_limit_transfer (prime_residue_limit pos unit)
      (proportion_initial prime_sample_grows H)
    exact fun _ _ n => ⟨fun r => ⟨r,lt_of_not_ge n⟩,And.left⟩
  have lim : Tendsto (fun X => proportion (Nat.primesLE X)
      (fun p => p ≡ C [MOD P] ∧ H < p ∧ p ≡ w [MOD M] ∧ Joint p T U V A J D))
      atTop (𝓝 (P.totient : ℝ)⁻¹) := by
    apply prime_limit_transfer large (Tower.almost_all A (J+D+T.card*6))
    intro p hp nn
    constructor
    · rintro ⟨r,hi⟩
      obtain ⟨e,h,pack⟩ := all p r
      exact ⟨r,hi,e,joint_of_towers h (pack hp hi) (not_not.mp nn)⟩
    · exact fun h => ⟨h.1,h.2.1⟩
  apply prime_limit_transfer lim (proportion_initial prime_sample_grows H)
  exact fun _ _ n => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,lt_of_not_ge n,h.2⟩⟩

/-- For all patterns the supporting reduced subprogressions have the
same prime density. This measures each chosen subprogression only. -/
theorem pattern_density (pm : 0 < M) (four : 4 ∣ M) (unit : w.Coprime M)
    (rw4 : w ≡ 1 [MOD 4]) (B K : ℕ) :
    ∃ (T : Finset ℕ) (P : ℕ), Products M B K T ∧ 0 < P ∧
      ∀ U V : Finset ℕ, ∃ C : ℕ, C.Coprime P ∧
        (∀ p : ℕ, p ≡ C [MOD P] → p ≡ w [MOD M] ∧ Pattern p T U V) ∧
        ∀ A J D : ℕ, Tendsto (fun X => proportion (Nat.primesLE X)
          (fun p => p ≡ C [MOD P] ∧ p ≡ w [MOD M] ∧ Joint p T U V A J D))
          atTop (𝓝 (P.totient : ℝ)⁻¹) := by
  obtain ⟨T,P,H,f,pos,h⟩ := packed_patterns pm four unit rw4 B K
  refine ⟨T,P,f,pos,fun U V => ?_⟩
  obtain ⟨C,co,all⟩ := h U V
  exact ⟨C,co,fun p e => ⟨(all p e).1,(all p e).2.1⟩,joint_limit pos co all⟩

theorem pattern_primes (pm : 0 < M) (four : 4 ∣ M) (unit : w.Coprime M)
    (rw4 : w ≡ 1 [MOD 4]) (B K : ℕ) :
    ∃ T : Finset ℕ, Products M B K T ∧ ∀ (U V : Finset ℕ) (A J D N : ℕ),
      ∃ p, p.Prime ∧ N < p ∧ p ≡ w [MOD M] ∧ Joint p T U V A J D := by
  obtain ⟨T,P,H,f,pos,h⟩ := packed_patterns pm four unit rw4 B K
  refine ⟨T,f,fun U V A J D N => ?_⟩
  obtain ⟨C,co,all⟩ := h U V
  obtain ⟨p,hp,big,r,tower⟩ := Tower.arbitrarily_large pos co A (J+D+T.card*6) (N+H)
  obtain ⟨e,patt,pack⟩ := all p r
  exact ⟨p,hp,by omega,e,joint_of_towers patt (pack hp (by omega)) tower⟩

end ErdosStraus.Mixed.Seed
