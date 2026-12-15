module

public import ErdosStraus.MixedSeed

/-!
The mixed success class is a unit, and forcing it creates no prime
factor of p+1 on the new modulus. A different unit class at the very
same modulus rules out every factorization of the product.
-/
public section
namespace ErdosStraus.Mixed.Seed
open Placement
variable {x q p : ℕ}

theorem hk_one (d : q ∣ t x) : h x*k x ≡ 1 [MOD q] := by
  rw [rel]
  exact ((dvd_mul_of_dvd_right d (L x)).modEq_zero_nat.add_left 1).trans (by rw [add_zero])

theorem coprime_h (x : ℕ) : (h x).Coprime (t x) := by
  have e := hk_one (dvd_refl (t x))
  have c : (h x*k x).Coprime (t x) := by
    rw [Nat.coprime_iff_gcd_eq_one,e.gcd_eq,Nat.gcd_one_left]
  exact c.of_dvd_left (dvd_mul_right _ _)

private theorem s_residue (eq : r x*u x ≡ 0 [MOD q]) (kq : k x ≡ 1 [MOD q]) :
    s x ≡ a x [MOD q] := by
  calc
    _ ≡ r x*u x+s x [MOD q] := by simpa using eq.symm.add_right (s x)
    _ = a x*k x := right_eq x
    _ ≡ a x [MOD q] := by simpa using kq.mul_left (a x)

private theorem u_residue (sq : s x ≡ a x [MOD q]) :
    u x ≡ (a x)^2 [MOD q] := by
  apply Nat.ModEq.add_right_cancel' (a x)
  rw [u_eq,show (a x)^2+a x = (a x+1)*a x by ring]
  exact sq.mul_left _

private theorem one_forbidden (seven : 7 ∣ a x) (prime : q.Prime)
    (dq : q ∣ t x) (r0 : q ∣ r x) (one : a x ≡ 1 [MOD q]) : False := by
  have e := (one.pow 2).mul ((one.add_right 2).pow 2)
  change a x ^ 2 * L x ≡ 9 [MOD q] at e
  rw [← r_eq] at e
  have f : r x + a x + 1 ≡ 2 [MOD q] := (r0.modEq_zero_nat.add one).add_right 1
  have d : q ∣ 7 := (f.symm.trans e).dvd'
  have qa := dvd_trans d seven
  have g := Nat.dvd_gcd qa dq
  rw [(a_t x).gcd_eq_one] at g
  exact prime.ne_one (Nat.eq_one_of_dvd_one g)

theorem not_one (even : 2 ∣ a x) (seven : 7 ∣ a x)
    (prime : q.Prime) (dq : q ∣ t x) : ¬h x ≡ 1 [MOD q] := by
  intro hq
  have kq : k x ≡ 1 [MOD q] := by
    simpa using (hq.symm.mul_right (k x)).trans (hk_one dq)
  have co : q.Coprime (a x) := (a_t x).symm.of_dvd_left dq
  have na : ¬q ∣ a x := prime.coprime_iff_not_dvd.mp co
  have dn : q ∣ r x*s x*u x := dq
  rcases prime.dvd_mul.mp dn with left | du
  · rcases prime.dvd_mul.mp left with dr | ds
    · have sq := s_residue (dvd_mul_of_dvd_left dr (u x)).modEq_zero_nat kq
      have uq : u x ≡ a x [MOD q] := by
        calc
          _ ≡ r x*s x+u x [MOD q] := by
            simpa using (dvd_mul_of_dvd_left dr (s x)).zero_modEq_nat.add_right (u x)
          _ = a x*h x := left_eq x
          _ ≡ a x [MOD q] := by simpa using hq.mul_left (a x)
      have a2 : a x*a x ≡ a x*1 [MOD q] := by
        rw [← pow_two,mul_one]
        exact (u_residue sq).symm.trans uq
      exact one_forbidden seven prime dq dr (a2.cancel_left_of_coprime co.gcd_eq_one)
    · have d : q ∣ h x+1 := by rw [h_eq]; exact dvd_mul_of_dvd_right ds _
      exact na (dvd_trans (((hq.add_right 1).dvd_iff (dvd_refl _)).mp d) even)
  · have sq := s_residue (dvd_mul_of_dvd_right du (r x)).modEq_zero_nat kq
    have d : q ∣ a x ^ 2 := ((u_residue sq).dvd_iff (dvd_refl _)).mp du
    exact na (prime.dvd_of_dvd_pow d)

theorem coprime_plus (even : 2 ∣ a x) (seven : 7 ∣ a x)
    (hit : t x ∣ p+h x) : (p+1).Coprime (t x) := by
  apply Nat.coprime_of_dvd
  intro q hq d dq
  exact not_one even seven hq dq (Nat.ModEq.add_left_cancel' p
    ((dvd_trans dq hit).modEq_zero_nat.trans d.zero_modEq_nat))

theorem coprime_p (hit : t x ∣ p+h x) : p.Coprime (t x) := by
  apply Nat.coprime_of_dvd
  intro q hq d dq
  have dh := (Nat.dvd_add_iff_right d).mpr (dvd_trans dq hit)
  have u := Nat.dvd_gcd dh dq
  rw [(coprime_h x).gcd_eq_one] at u
  exact hq.ne_one (Nat.eq_one_of_dvd_one u)

theorem divisible (even : 2 ∣ a x) (rem : p ≡ 1 [MOD 4]) (d : t x ∣ p+h x) :
    4*t x ∣ p+h x := by
  have co : Nat.Coprime 4 (t x) :=
    (show 2^2 = 4 by decide) ▸ ((a_t x).of_dvd_left even).pow_left 2
  exact co.mul_dvd_of_dvd_of_dvd (((rem.add_right (h x)).dvd_iff (dvd_refl _)).mpr
    (by rw [add_comm]; exact (signs x even).2)) d

theorem miss {t : ℕ} (pp : p ≡ 1 [MOD 4*t]) : ¬Shared p t := by
  intro yes
  have pos := yes.size.1
  obtain ⟨b,c,_,_,h,_,pb,pc,_,_,bc,_,prod,_,dh,_,hit,_⟩ := yes
  have sh : Shape 1 b c := ⟨by decide,pb,pc,bc,one_dvd _⟩
  have le := (Nat.le_of_dvd (add_pos pb pc) dh).trans sh.bound
  rw [prod] at le
  have d := ((pp.add_right h).dvd_iff (dvd_refl _)).mp hit
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) d

end ErdosStraus.Mixed.Seed
