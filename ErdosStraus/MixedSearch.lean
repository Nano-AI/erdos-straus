module

public import ErdosStraus.MixedNormalize

/-!
A short exact search for a shared product. For each small factor b of t
there is at most one h for each placement. The Type I formula computes
the complementary divisor from p*(b+c), so no modular inverse is needed.
-/
public section
namespace ErdosStraus.Mixed
open Placement
variable {p t s h b c R : ℕ} {one : Bool}

@[expose] def shift (one : Bool) (p t s : ℕ) : ℕ :=
  if one then s / (4*t - (p*s)%(4*t)) else 4*t - p%(4*t)

@[expose] def val (one : Bool) (p h : ℕ) : ℕ :=
  if one then 1+p*h else p+h

private theorem opposite {x m a : ℕ} (pa : 0 < a) (small : a < m) (dv : m ∣ x+a) :
    m-x%m = a := by
  have lt := Nat.mod_lt x (pa.trans small)
  have d := (((Nat.mod_modEq x m).add_right a).dvd_iff (dvd_refl _)).mpr dv
  obtain ⟨y,hy⟩ := d
  have py := Nat.pos_of_mul_pos_left (show 0 < m*y by rw [← hy]; omega)
  have le : y ≤ 1 := by
    by_contra! big
    have := Nat.mul_le_mul_left m (show 2 ≤ y from big)
    omega
  rw [show y = 1 by omega,mul_one] at hy
  omega

theorem shift_unique (ps : 0 < s) (small : s < 4*t)
    (d : h ∣ s) (hit : 4*t ∣ val one p h) : shift one p t s = h := by
  cases one
  · exact opposite (Nat.pos_of_dvd_of_pos d ps) ((Nat.le_of_dvd ps d).trans_lt small) hit
  · change 4*t ∣ 1+p*h at hit
    obtain ⟨a,ea⟩ := d
    have pa := Nat.pos_of_mul_pos_left (show 0 < h*a by rwa [← ea])
    have le := Nat.le_of_dvd ps (show a ∣ s by rw [ea]; exact dvd_mul_left _ _)
    have dv : 4*t ∣ p*s+a := by
      rw [show p*s+a = (1+p*h)*a by rw [ea]; ring]
      exact dvd_mul_of_dvd_left hit _
    change s / (4*t - (p*s)%(4*t)) = h
    rw [opposite pa (le.trans_lt small) dv,ea,Nat.mul_div_cancel _ pa]

@[expose] def probe (one : Bool) (p t b : ℕ) : Bool :=
  let c := t/b
  let h := shift one p t (b+c)
  decide (b ∣ t) && decide (b.Coprime c) && decide (h ∣ b+c) && decide (4*t ∣ val one p h)

@[expose] def search (one : Bool) (p t R : ℕ) : Bool :=
  (List.range R).any (probe one p t)

private theorem search_of_sorted (ht : t < R^2) (pb : 0 < b) (le : b ≤ c)
    (co : b.Coprime c) (prod : b*c = t) (dh : h ∣ b+c) (dv : 4*t ∣ val one p h) :
    search one p t R = true := by
  have hit : b < R := by
    have l : b^2 ≤ t := by rw [pow_two,← prod]; exact Nat.mul_le_mul_left _ le
    exact lt_of_not_ge fun v => (l.trans_lt ht).not_ge (Nat.pow_le_pow_left v _)
  apply List.any_eq_true.mpr
  refine ⟨b,List.mem_range.mpr hit,?_⟩
  have sh : Shape 1 b c := ⟨by decide,pb,pb.trans_le le,co,one_dvd _⟩
  have pt : 0 < t := prod ▸ Nat.mul_pos pb (pb.trans_le le)
  have bound := sh.bound
  rw [prod] at bound
  have eq := shift_unique (Nat.add_pos_left pb _) (by omega : b+c < 4*t) dh dv
  have div : t/b = c := by rw [← prod,mul_comm,Nat.mul_div_cancel _ pb]
  simp only [probe,div,eq,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨c,prod.symm⟩,co⟩,dh⟩,dv⟩

theorem search_iff (pt : 0 < t) (ht : t < R^2) :
    search one p t R = true ↔
    ∃ b c h, 0 < b ∧ 0 < c ∧ b.Coprime c ∧ b*c = t ∧ h ∣ b+c ∧ 4*t ∣ val one p h := by
  constructor
  · intro yes
    obtain ⟨b,_,h⟩ := List.any_eq_true.mp yes
    simp only [probe,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨d,co⟩,dh⟩,dv⟩ := h
    have eq := Nat.mul_div_cancel' d
    exact ⟨b,t/b,_,Nat.pos_of_dvd_of_pos d pt,
      Nat.pos_of_mul_pos_left (by rw [eq]; exact pt : 0 < b*(t/b)),co,eq,dh,dv⟩
  rintro ⟨b,c,h,pb,pc,co,prod,dh,dv⟩
  rcases le_total b c with le | le
  · exact search_of_sorted ht pb le co prod dh dv
  · exact search_of_sorted ht pc le co.symm ((mul_comm _ _).trans prod)
      (by rw [add_comm]; exact dh) dv

theorem search_both (pt : 0 < t) (ht : t < R^2) :
    (search false p t R && search true p t R) = true ↔ Shared p t := by
  rw [Bool.and_eq_true,search_iff pt ht,search_iff pt ht]
  constructor
  · rintro ⟨⟨b,c,h,pb,pc,co,z,dh,dv⟩,⟨d,e,k,pd,pe,co',w,dk,du⟩⟩
    exact ⟨b,c,d,e,h,k,pb,pc,pd,pe,co,co',z,w,dh,dk,dv,du⟩
  · rintro ⟨b,c,d,e,h,k,pb,pc,pd,pe,co,co',z,w,dh,dk,dv,du⟩
    exact ⟨⟨b,c,h,pb,pc,co,z,dh,dv⟩,⟨d,e,k,pd,pe,co',w,dk,du⟩⟩

@[expose] def findShared (p R : ℕ) : Bool :=
  (List.range ((p+1)/3)).any fun x =>
    let t := x+1
    decide (4*t - p%(4*t) ≤ t+1) && search false p t R && search true p t R

theorem findShared_iff (big : (p+1)/3 < R^2) :
    findShared p R = true ↔ ∃ t, Shared p t := by
  rw [findShared,List.any_eq_true]
  constructor
  · rintro ⟨x,h,yes⟩
    have lt := List.mem_range.mp h
    simp only [Bool.and_eq_true] at yes
    exact ⟨x+1,(search_both (by omega : 0 < x+1) (by omega : x+1 < R^2)).mp
      (by rw [Bool.and_eq_true]; exact ⟨yes.1.2,yes.2⟩)⟩
  rintro ⟨t,ht⟩
  obtain ⟨pt,le⟩ := ht.size
  have r := (search_both pt (by omega : t < R^2)).mpr ht
  rw [Bool.and_eq_true] at r
  refine ⟨t-1,List.mem_range.mpr (by omega),?_⟩
  simp only [Nat.sub_add_cancel pt,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,r.1⟩,r.2⟩
  obtain ⟨b,c,_,_,h,_,pb,pc,_,_,co,_,prod,_,dh,_,hit,_⟩ := ht
  have sh : Shape 1 b c := ⟨by decide,pb,pc,co,one_dvd _⟩
  have l := (Nat.le_of_dvd (add_pos pb pc) dh).trans sh.bound
  rw [prod] at l
  rw [opposite (Nat.pos_of_dvd_of_pos dh (add_pos pb pc)) (by omega : h < 4*t) hit]
  exact l

end ErdosStraus.Mixed
