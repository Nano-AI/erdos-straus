module

public import ErdosStraus.ProductDensity
public import ErdosStraus.TwoResidues
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Int.GCD

/-! An exact search for a fixed Type I product without factoring 4d+1.
Use s = squareStep d and compute two residues modulo 4s. The strict
upper bound on q is retained, even when 4d+1 is larger than p. -/
public section
namespace ErdosStraus

/-- Every product hit has 2s < p since s divides the first denominator. -/
theorem atProduct_step_lt {d p : ℕ} (hd : 0 < d) (hit : AtProduct d p) :
    2*squareStep d hd < p := by
  obtain ⟨_,q,x,hq,lt,eq,dx,_⟩ := hit
  have le := Nat.le_of_dvd (by omega : 0 < x) ((squareStep_iff hd x).mp dx)
  omega

/-- The decomposition d = sD with D dividing s gives the bound
4d+1 ≤ 4s²+1 required by the two-residue test. -/
theorem squareStep_split {d : ℕ} (hd : 0 < d) :
    ∃ D, D ∣ squareStep d hd ∧ d = squareStep d hd*D := by
  obtain ⟨D,eq⟩ := (squareStep_iff hd d).mp (by rw [pow_two]; exact dvd_mul_right _ _)
  obtain ⟨hs,ds⟩ := squareStep_spec hd
  refine ⟨D,Nat.dvd_of_mul_dvd_mul_left hs ?_,eq⟩
  rw [← eq,← pow_two]
  exact ds

/-- To enumerate canonical products write d = MD² and s = MD.
Discarding nonsquarefree M removes all nonminimal choices of s. -/
theorem squareStep_eq_iff_squarefree {d M D : ℕ} (hd : 0 < d) (eq : d = M*D^2) :
    squareStep d hd = M*D ↔ Squarefree M := by
  obtain ⟨hs,ds⟩ := squareStep_spec hd
  constructor
  · intro step k hk
    obtain ⟨r,mr⟩ := hk
    have dx : d ∣ (k*r*D)^2 := ⟨r,by rw [eq,mr]; ring⟩
    have sx := (squareStep_iff hd _).mp dx
    rw [step,mr,show k*k*r*D = k*r*D*k by ring] at sx hs
    have pos := Nat.pos_of_mul_pos_right hs
    have k1 := Nat.eq_one_of_dvd_one
      (Nat.dvd_of_mul_dvd_mul_left pos (show k*r*D*k ∣ k*r*D*1 by simpa using sx))
    rw [k1]
    exact isUnit_one
  · intro sf
    apply Nat.dvd_antisymm
    · apply (squareStep_iff hd _).mp
      exact ⟨M,by rw [eq]; ring⟩
    · have Dpos : 0 < D^2 := Nat.pos_of_mul_pos_left (eq ▸ hd : 0 < M*D^2)
      have dv := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
        (dvd_trans (show D^2 ∣ d by rw [eq]; exact dvd_mul_left _ _) ds)
      obtain ⟨t,st⟩ := dv
      rw [st,eq,mul_pow,mul_comm M] at ds
      have mt := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
        (Nat.dvd_of_mul_dvd_mul_left Dpos ds)
      rw [st,mul_comm M]
      exact Nat.mul_dvd_mul_left _ mt

/-- Exact criterion at every product. Here a and b are the least
residues of −p and −1/p modulo 4s, respectively. -/
theorem atProduct_iff_two_residues {d p a b : ℕ} (hd : 0 < d) (hm : p%4 = 1)
    (ha : a < 4*squareStep d hd) (hb : b < 4*squareStep d hd)
    (inv : a*b ≡ 1 [MOD 4*squareStep d hd]) (pa : 4*squareStep d hd ∣ p+a) :
    AtProduct d p ↔
      (a ≤ 2*squareStep d hd ∧ a ∣ 4*d+1 ∧ a < p) ∨
      (b ≤ 2*squareStep d hd ∧ b ∣ 4*d+1 ∧ 4*d+1 < b*p) := by
  obtain ⟨D,ds,eq⟩ := squareStep_split hd
  have test := two_residue_below_iff (p := p) (squareStep_spec hd).1 ds ha hb inv
  rw [mul_assoc 4 (squareStep d hd) D,← eq] at test
  rw [← test]
  constructor
  · rintro ⟨_,q,x,_,lt,hs,dx,dq⟩
    have pq : 4*squareStep d hd ∣ p+q := by
      rw [← hs]
      exact Nat.mul_dvd_mul_left _ ((squareStep_iff hd x).mp dx)
    exact ⟨q,dq,Nat.ModEq.add_left_cancel' p
      (pq.modEq_zero_nat.trans pa.zero_modEq_nat),lt⟩
  · rintro ⟨q,dq,qa,lt⟩
    obtain ⟨k,hk⟩ := ((qa.add_left p).dvd_iff (dvd_refl _)).mpr pa
    rw [mul_assoc] at hk
    exact ⟨hm,q,_,by omega,lt,hk.symm,
      (squareStep_iff hd _).mpr (dvd_mul_right _ _),dq⟩

/-- In the remaining range 2s < p, the residues always exist. -/
theorem product_residues_exist {p s : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hs : 0 < s) (small : 2*s < p) :
    ∃ a b, a < 4*s ∧ b < 4*s ∧ a*b ≡ 1 [MOD 4*s] ∧ 4*s ∣ p+a := by
  have pm : p.Coprime (4*s) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp h with h4|ds
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    · have := Nat.le_of_dvd hs ds
      omega
  let a := 4*s - p%(4*s)
  have pa : 4*s ∣ p+a := by
    have h := (Nat.mod_modEq p (4*s)).symm.add_right a
    rw [show p%(4*s)+a = 4*s from Nat.add_sub_of_le
      (Nat.mod_lt p (by omega : 0 < 4*s)).le] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans Nat.modulus_modEq_zero)
  have ca : a.Coprime (4*s) := by
    refine Nat.coprime_of_dvd fun q hq qa qs => ?_
    have qp := (Nat.dvd_add_iff_left qa).mpr (dvd_trans qs pa)
    have one := Nat.dvd_gcd qp qs
    rw [pm.gcd_eq_one] at one
    exact hq.ne_one (Nat.eq_one_of_dvd_one one)
  have ha : a < 4*s := by
    by_contra! le
    have eq : a = 4*s := by unfold a at *; omega
    rw [eq,Nat.coprime_self] at ca
    omega
  obtain ⟨b,hb,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime ca (by omega)
  exact ⟨a,b,ha,hb,by rw [Nat.ModEq,Nat.mod_eq_of_lt (show 1 < 4*s by omega),eq],pa⟩

end ErdosStraus
