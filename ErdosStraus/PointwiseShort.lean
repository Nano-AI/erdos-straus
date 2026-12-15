module

public import ErdosStraus.PointwiseHeight
public import ErdosStraus.DivisorEnvelope
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Short indices. Each case uses a key with three coordinates. The first
lies in [0,R] and the others are ranks in lists of divisors.
-/
public section
noncomputable section
namespace ErdosStraus.Pointwise
open Finset
variable {m n R : ℕ} {r s : Row m n}

abbrev Key := ℕ × ℕ × ℕ

@[expose] def keys (n R : ℕ) : Finset Key :=
  range (R+1) ×ˢ range (envelope (height n)) ×ˢ range (envelope (height n))

theorem mem_keys {x a b : ℕ} :
    (x,a,b) ∈ keys n R ↔ x ≤ R ∧ a < envelope (height n) ∧ b < envelope (height n) := by
  simp only [keys,mem_product,mem_range,Nat.lt_succ_iff]

namespace Row
variable (r : Row m n)

@[expose] def acKey : Key :=
  (r.a*r.c, rank (r.a*r.c) r.a, rank (r.P₂*r.a+r.P₃*r.c) r.b)

@[expose] def bcKey : Key :=
  (r.b*r.c, rank (r.b*r.c) r.b, rank (r.P₁*r.b+r.P₃*r.c) r.a)

@[expose] def cdKey : Key :=
  (r.c*r.d, rank (r.c*r.d) r.c,
    rank (r.P₁*r.P₂+m*r.P₃*r.c^2*r.d) (m*r.a*r.c*r.d-r.P₁))

theorem acKey_mem (h : r.a*r.c ≤ R) : r.acKey ∈ keys n R := by
  have hn : 6*n^2 ≤ 18*n^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right r.den (by decide))
  exact mem_keys.mpr ⟨h,rank_lt (dvd_mul_right _ _) (Nat.mul_pos r.ha r.hc)
    (r.ac_le.trans ((three_le_eighteen n).trans (height_mono n))),
    rank_lt r.b_dvd (Nat.add_pos_left (Nat.mul_pos r.pos₂ r.ha) _)
      (r.b_base_le.trans (hn.trans (height_mono n)))⟩

theorem bcKey_mem (h : r.b*r.c ≤ R) : r.bcKey ∈ keys n R :=
  mem_keys.mpr ⟨h,rank_lt (dvd_mul_right _ _) (Nat.mul_pos r.hb r.hc)
    (r.bc_le.trans (height_mono n)),
    rank_lt r.a_dvd (Nat.add_pos_left (Nat.mul_pos r.pos₁ r.hb) _)
      (r.a_base_le.trans (height_mono n))⟩

theorem cdKey_mem (h : r.c*r.d ≤ R) : r.cdKey ∈ keys n R :=
  mem_keys.mpr ⟨h,rank_lt (dvd_mul_right _ _) (Nat.mul_pos r.hc r.hd)
    (r.cd_le.trans ((three_le_eighteen n).trans (height_mono n))),
    rank_lt r.gap_dvd (Nat.add_pos_left (Nat.mul_pos r.pos₁ r.pos₂) _)
      (r.gap_base_le.trans (height_mono n))⟩

end Row

namespace Indices
variable (i : Indices r)

@[expose] def yKey : Key := (i.y/m, rank (r.P₃+r.q*i.y) r.a,rank (r.P₃+r.q*i.y) r.b)
@[expose] def zKey : Key := (i.z/m, rank (r.P₁+r.u*i.z) r.a,rank (r.P₁+r.u*i.z) r.c)

theorem ya : r.a ∣ r.P₃+r.q*i.y := by rw [← i.ey]; exact ⟨m*r.b*r.d,by ring⟩
theorem yb : r.b ∣ r.P₃+r.q*i.y := by rw [← i.ey]; exact ⟨m*r.a*r.d,by ring⟩
theorem za : r.a ∣ r.P₁+r.u*i.z := by rw [← i.ez]; exact ⟨m*r.c*r.d,by ring⟩
theorem zc : r.c ∣ r.P₁+r.u*i.z := by rw [← i.ez]; exact ⟨m*r.a*r.d,by ring⟩

theorem yKey_mem (h : i.y ≤ m*R) : i.yKey ∈ keys n R := by
  have p := Nat.add_pos_left r.pos₃ (r.q*i.y)
  have w : r.P₃+r.q*i.y ≤ height n := by rw [← i.ey]; exact r.abd_le.trans (height_mono n)
  exact mem_keys.mpr ⟨Nat.div_le_of_le_mul h,rank_lt i.ya p w,rank_lt i.yb p w⟩

theorem zKey_mem (h : i.z ≤ m*R) : i.zKey ∈ keys n R := by
  have p := Nat.add_pos_left r.pos₁ (r.u*i.z)
  have w : r.P₁+r.u*i.z ≤ height n := by
    rw [← i.ez]; exact r.top.trans ((three_le_eighteen n).trans (height_mono n))
  exact mem_keys.mpr ⟨Nat.div_le_of_le_mul h,rank_lt i.za p w,rank_lt i.zc p w⟩

end Indices

private theorem div_inj {x y : ℕ} (d : x / m = y / m) (e : x ≡ y [MOD m]) : x = y := by
  calc
    _ = m*(x/m)+x%m := (Nat.div_add_mod _ _).symm
    _ = m*(y/m)+y%m := by rw [d,show x%m = y%m from e]
    _ = _ := Nat.div_add_mod _ _

namespace Pattern
variable (h : Pattern r s) {i : Indices r} {i' : Indices s}
include h

theorem yKey_inj (e : i.yKey = i'.yKey) : r.denoms = s.denoms := by
  simp only [Indices.yKey,Prod.mk.injEq] at e
  have y := div_inj e.1 (index_modEq (P := r.P₃) (x := r.a*r.b*r.d)
    (x' := s.a*s.b*s.d) r.qm (by rw [← mul_assoc,← mul_assoc,i.ey])
      (by rw [← mul_assoc,← mul_assoc,h.w,h.q,i'.ey]))
  have w : r.P₃+r.q*i.y = s.P₃+s.q*i'.y := by rw [h.w,h.q,y]
  have p := Nat.add_pos_left r.pos₃ (r.q*i.y)
  have a : r.a = s.a := rank_inj i.ya (by rw [w]; exact i'.ya) p (e.2.1.trans (by rw [w]))
  have b : r.b = s.b := rank_inj i.yb (by rw [w]; exact i'.yb) p (e.2.2.trans (by rw [w]))
  apply h.recoverABD i i' a b
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos r.num r.ha) r.hb)
  rw [i.ey,w,a,b,i'.ey]

theorem zKey_inj (e : i.zKey = i'.zKey) : r.denoms = s.denoms := by
  simp only [Indices.zKey,Prod.mk.injEq] at e
  have z := div_inj e.1 (index_modEq (P := r.P₁) (x := r.a*r.c*r.d)
    (x' := s.a*s.c*s.d) r.um (by rw [← mul_assoc,← mul_assoc,i.ez])
      (by rw [← mul_assoc,← mul_assoc,h.p,h.u,i'.ez]))
  have w : r.P₁+r.u*i.z = s.P₁+s.u*i'.z := by rw [h.p,h.u,z]
  have p := Nat.add_pos_left r.pos₁ (r.u*i.z)
  have a : r.a = s.a := rank_inj i.za (by rw [w]; exact i'.za) p (e.2.1.trans (by rw [w]))
  have c : r.c = s.c := rank_inj i.zc (by rw [w]; exact i'.zc) p (e.2.2.trans (by rw [w]))
  apply h.recoverACD i i' a c
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos r.num r.ha) r.hc)
  rw [i.ez,w,a,c,i'.ez]

theorem acKey_inj (e : r.acKey = s.acKey) : r.denoms = s.denoms := by
  simp only [Row.acKey,Prod.mk.injEq] at e
  have a : r.a = s.a := rank_inj (dvd_mul_right _ _) (by rw [e.1]; exact dvd_mul_right _ _)
    (Nat.mul_pos r.ha r.hc) (e.2.1.trans (by rw [e.1]))
  have c := Nat.eq_of_mul_eq_mul_left r.ha (e.1.trans (by rw [a] : s.a*s.c = r.a*s.c))
  have w : r.P₂*r.a+r.P₃*r.c = s.P₂*s.a+s.P₃*s.c := by rw [h.t,h.w,a,c]
  apply h.recoverABC a _ c
  exact rank_inj r.b_dvd (by rw [w]; exact s.b_dvd)
    (Nat.add_pos_left (Nat.mul_pos r.pos₂ r.ha) _) (e.2.2.trans (by rw [w]))

theorem bcKey_inj (e : r.bcKey = s.bcKey) : r.denoms = s.denoms := by
  simp only [Row.bcKey,Prod.mk.injEq] at e
  have b : r.b = s.b := rank_inj (dvd_mul_right _ _) (by rw [e.1]; exact dvd_mul_right _ _)
    (Nat.mul_pos r.hb r.hc) (e.2.1.trans (by rw [e.1]))
  have c := Nat.eq_of_mul_eq_mul_left r.hb (e.1.trans (by rw [b] : s.b*s.c = r.b*s.c))
  have w : r.P₁*r.b+r.P₃*r.c = s.P₁*s.b+s.P₃*s.c := by rw [h.p,h.w,b,c]
  apply h.recoverABC _ b c
  exact rank_inj r.a_dvd (by rw [w]; exact s.a_dvd)
    (Nat.add_pos_left (Nat.mul_pos r.pos₁ r.hb) _) (e.2.2.trans (by rw [w]))

theorem cdKey_inj (i : Indices r) (i' : Indices s) (e : r.cdKey = s.cdKey) :
    r.denoms = s.denoms := by
  simp only [Row.cdKey,Prod.mk.injEq] at e
  have c : r.c = s.c := rank_inj (dvd_mul_right _ _) (by rw [e.1]; exact dvd_mul_right _ _)
    (Nat.mul_pos r.hc r.hd) (e.2.1.trans (by rw [e.1]))
  have d := Nat.eq_of_mul_eq_mul_left r.hc (e.1.trans (by rw [c] : s.c*s.d = r.c*s.d))
  have w : r.P₁*r.P₂+m*r.P₃*r.c^2*r.d = s.P₁*s.P₂+m*s.P₃*s.c^2*s.d := by
    rw [h.p,h.t,h.w,c,d]
  have z : m*r.a*r.c*r.d-r.P₁ = m*s.a*s.c*s.d-s.P₁ :=
    rank_inj r.gap_dvd (by rw [w]; exact s.gap_dvd) (Nat.add_pos_left (Nat.mul_pos r.pos₁ r.pos₂) _)
      (e.2.2.trans (by rw [w]))
  have p := r.lower
  have p' := s.lower
  rw [h.p] at z p
  have t : m*r.a*r.c*r.d = m*s.a*s.c*s.d := by omega
  rw [c,d] at t
  exact h.recoverACD i i' (Nat.eq_of_mul_eq_mul_left r.num (Nat.eq_of_mul_eq_mul_right s.hc
    (Nat.eq_of_mul_eq_mul_right s.hd t))) c d

end Pattern
end ErdosStraus.Pointwise
