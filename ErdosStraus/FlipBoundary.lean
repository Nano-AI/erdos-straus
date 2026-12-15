module

public import ErdosStraus.FlipTargetSharp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The improved inequality is attained at every b ≡ 11 mod 12. The
resulting p is not necessarily prime. One explicit prime witness
occurs at b=59.
-/
public section
namespace ErdosStraus.Flip

theorem attain_weak {b : ℕ} (hb : b%12 = 11) :
    ∃ p a s d, 1 < p ∧ p%4 = 1 ∧ Weak p a b s ∧ p = 1+a*b*d ∧
      3*(a*b) = (d+4)*(d+5) := by
  let a := (b+1)/3
  let s := a*b-1
  let d := b-4
  let c := a*b-(a+b)
  let p := 1+a*b*d
  have pa : 0 < a := by unfold a; omega
  have pb : 0 < b := by omega
  have pd : 0 < d := by unfold d; omega
  have ha : 3*a = b+1 := by unfold a; omega
  have co : a.Coprime b := by
    apply Nat.Coprime.coprime_dvd_left (show a ∣ b+1 from ⟨3,by omega⟩)
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have big : a+b < a*b := by
    have t := Nat.mul_le_mul_left a (by omega : 11 ≤ b)
    omega
  have r : Normal 1 p a b s c d 1 1 3 :=
    ⟨by decide,pa,pb,co,by unfold c; omega,pd,by decide,by decide,by decide,
      by rw [one_mul],by rw [one_mul,mul_one]; unfold s; omega,
      by rw [one_mul,mul_one]; unfold c; omega,by omega,by rw [one_mul,mul_one,mul_one]; unfold d; omega⟩
  have f : Weak p a b s := ⟨r.hit,r.target_iff.mpr (.inr (by unfold d; omega))⟩
  have hm : p%4 = 1 := by
    have h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega : 4 ∣ a) b) d
    unfold p
    omega
  exact ⟨p,a,s,d,Nat.lt_add_of_pos_right (by positivity),hm,f,rfl,
    (r.target_equality hm f).mpr ⟨ha,by unfold s; omega,by unfold d; omega,hb⟩⟩

theorem Example.boundary : Nat.Prime 64901 ∧ 64901%4 = 1 ∧ Weak 64901 20 59 1179 ∧
    64901 = 1+20*59*55 ∧ 3*(20*59) = (55+4)*(55+5) := by
  exact ⟨by norm_num,by decide,
    ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,.inr (by decide)⟩,
    by decide,by decide⟩

end ErdosStraus.Flip
