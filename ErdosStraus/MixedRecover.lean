module

public import ErdosStraus.MixedKeys

/-!
Recovery of the entire oriented row in both cases. Equality of two
divisor ranks is used only after equality of the underlying integers.
-/
public section
noncomputable section
namespace ErdosStraus.Mixed.Row
open Pointwise (rank rank_inj)
variable {r s : Row} {n m b d : ℕ}

private theorem div_unique (nd : b ∣ n) (md : d ∣ m) (np : 0 < n) (eq : n = m)
    (k : rank n b = rank m d) : b = d := by
  subst m
  exact rank_inj nd md np k

private theorem recover (bb : r.b = s.b) (dd : r.d = s.d) (hh : r.h = s.h)
    (tt : r.t = s.t) (extra : r.L = s.L ∨ r.A = s.A) : r = s := by
  have cc : r.c = s.c := by
    apply Nat.eq_of_mul_eq_mul_left r.left.pb
    exact tt.trans (by rw [bb])
  have ee : r.e = s.e := by
    apply Nat.eq_of_mul_eq_mul_left r.right.pb
    rw [← r.common,dd,← s.common]; exact tt
  have aa : r.a = s.a := by
    apply Nat.eq_of_mul_eq_mul_right r.ph
    rw [← r.first,bb,cc,s.first,hh]
  have lk : r.L = s.L ∧ r.k = s.k := by
    rcases extra with ll | prod
    · refine ⟨ll,Nat.eq_of_mul_eq_mul_left r.ph ?_⟩
      rw [r.rel,hh,s.rel,ll,bb,cc]
    have ff : r.f = s.f := by
      apply Nat.eq_of_mul_eq_mul_left r.left.pa
      exact prod.trans (by rw [aa])
    have kk : r.k = s.k := by
      apply Nat.eq_of_mul_eq_mul_left r.right.pa
      rw [← r.second,dd,ee,s.second,ff]
    refine ⟨Nat.eq_of_mul_eq_mul_right r.pt ?_,kk⟩
    apply Nat.add_left_cancel (n := 1)
    unfold t
    rw [← r.rel,hh,kk,bb,cc,s.rel]
  obtain ⟨ll,kk⟩ := lk
  have ff : r.f = s.f := by
    apply Nat.eq_of_mul_eq_mul_right r.pk
    rw [← r.second,dd,ee,s.second,kk]
  exact Row.ext bb cc dd ee aa ff hh kk ll

theorem first_inj (eq : r.firstKey = s.firstKey) : r = s := by
  simp only [firstKey,Prod.mk.injEq] at eq
  obtain ⟨n,i,j,k,l⟩ := eq
  have bb := div_unique r.b_div_big s.b_div_big r.big_pos n i
  have aa := div_unique r.a_div_big s.a_div_big r.big_pos n j
  have ll : r.L = s.L := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos r.left.pb r.left.pa)
    exact n.trans (by rw [bb,aa])
  have hh := div_unique r.h_div s.h_div r.test_pos
    (show r.test = s.test by unfold test; rw [ll,bb]) k
  have cc : r.c = s.c := by
    apply Nat.add_left_cancel (n := r.b)
    rw [r.first,aa,hh,bb,s.first]
  have tt : r.t = s.t := by unfold t; rw [bb,cc]
  have dd := div_unique r.db s.db r.pt tt l
  exact recover bb dd hh tt (.inl ll)

theorem second_inj (eq : r.secondKey = s.secondKey) : r = s := by
  simp only [secondKey,Prod.mk.injEq] at eq
  obtain ⟨n,i,x,k,l⟩ := eq
  have bb := div_unique r.b_div_small s.b_div_small r.small_pos n i
  have jj : r.j = s.j := by
    apply Nat.eq_of_mul_eq_mul_left r.left.pb
    exact n.trans (by rw [bb])
  have dd := div_unique r.d_div s.d_div (Nat.add_pos_right _ r.pj)
    (show r.b^2+r.j = s.b^2+s.j by rw [bb,jj]) x
  have prod := div_unique r.A_div s.A_div r.factors_pos
    (show r.factors = s.factors by unfold factors; rw [bb,dd,jj]) k
  have uu : r.U = s.U := by unfold U; rw [bb,dd]
  have tt : r.t = s.t := by
    apply Nat.eq_of_mul_eq_mul_left r.pj
    apply Nat.add_right_cancel (m := r.A*r.U)
    rw [r.jt,jj,prod,uu,s.jt]
  have cc : r.c = s.c := by
    apply Nat.eq_of_mul_eq_mul_left r.left.pb
    exact tt.trans (by rw [bb])
  have hh := div_unique r.dh s.dh (add_pos r.left.pb r.left.pc)
    (show r.b+r.c = s.b+s.c by rw [bb,cc]) l
  exact recover bb dd hh tt (.inr prod)

@[expose] def encode (T : ℕ) (r : Row) : Bool × Key :=
  if r.big ≤ limit T then (true,r.firstKey) else (false,r.secondKey)

theorem injective (T : ℕ) : Function.Injective (encode T) := by
  intro r s eq
  unfold encode at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
  all_goals first | exact first_inj eq.2 | exact second_inj eq.2 | cases eq.1

end ErdosStraus.Mixed.Row
