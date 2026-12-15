module

public import ErdosStraus.MixedAffine

/-!
Select the two polynomial factorizations for a double hit. For a
single hit use 1 · t. Each supported side has a different shift from
all the other products on that side.
-/
public section
namespace ErdosStraus.Mixed.Seed
variable {p x y q B M : ℕ} {U V v w : Bool} {S : Finset ℕ} {Q : ℕ → ℕ}

@[expose] def select (x q : ℕ) (v : Bool) : Bool → Atom
  | true => if v then ⟨a x,r x*s x,u x,h x⟩ else ⟨a x,r x*u x,s x,k x⟩
  | false => ⟨(t x+1)/q,1,t x,q⟩

theorem pair_left (x : ℕ) (q : ℕ) : (select x q true true).Valid (t x) := by
  have l := left x
  have a_lt := (ps x).trans (pu x)
  have r_lt : u x < r x*s x := (pr x).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (ps x)))
  exact ⟨l,rfl,left_eq x,(pa x).trans (ph x),(a_lt.trans r_lt).ne,a_lt.ne,r_lt.ne'⟩

theorem pair_right (x : ℕ) (q : ℕ) : (select x q false true).Valid (t x) := by
  have l := right x
  have r_lt : s x < r x*u x := ((pu x).trans (pr x)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (pu x)))
  exact ⟨l,prod_eq x,right_eq x,(pa x).trans (pk x),((ps x).trans r_lt).ne,(ps x).ne,r_lt.ne'⟩

theorem Solo.valid (l : Solo x q) (v : Bool) :
    (select x q v false).Valid (t x) := by
  let d := (t x+1)/q
  have ed : t x+1 = d*q := (Nat.div_mul_cancel (dvd_trans l.div (a_div x))).symm
  have gd : 1 < d := by
    by_contra! le
    have hi := Nat.mul_le_mul_right q le
    rw [one_mul,← ed] at hi
    have := l.low
    omega
  have lt : d < t x := by
    have hi := Nat.mul_le_mul_left d (show 3 ≤ q from l.pos)
    rw [← ed] at hi
    omega
  have sum : 1+t x = d*q := (add_comm _ _).trans ed
  exact ⟨⟨Nat.zero_lt_of_lt gd,Nat.zero_lt_one,Nat.zero_lt_of_lt lt,
    Nat.coprime_one_left _,⟨q,sum⟩⟩,one_mul _,sum,(by have := l.pos; omega : 1 < q),
    gd.ne',lt.ne,(gd.trans lt).ne⟩

theorem Request.active (req : Request x q p U V) (l : Solo x q) (even : 2 ∣ a x)
    (onSide : (if v then U else V) = true) :
    (select x q v (U && V)).Active p (t x) v := by
  cases v <;> cases U <;> cases V <;> try contradiction
  · refine ⟨l.valid false,?_⟩
    rw [Atom.form_one]; exact req
  · refine ⟨pair_right x q,?_⟩
    rw [Atom.form_one]; exact both_one even req
  · refine ⟨l.valid true,?_⟩
    rw [Atom.form_two]; exact req
  · refine ⟨pair_left x q,?_⟩
    rw [Atom.form_two]; exact req

theorem Labelled.recover (f : Labelled M B S Q) (hx : x ∈ S) (hy : y ∈ S)
    (eq : (select x (Q x) v U).h = (select y (Q y) v V).h) : x = y := by
  cases U <;> cases V <;> cases v <;> simp only [select, Bool.false_eq_true, ite_false,
    ite_true] at eq
  · exact f.distinct_q hx hy eq
  · exact f.distinct_q hx hy eq
  · exact ((lt_of_le_of_lt (f.low x hx y hy) (pk y)).ne eq).elim
  · exact ((lt_of_le_of_lt (f.low x hx y hy) (ph y)).ne eq).elim
  · exact ((lt_of_le_of_lt (f.low y hy x hx) (pk x)).ne eq.symm).elim
  · exact ((lt_of_le_of_lt (f.low y hy x hx) (ph x)).ne eq.symm).elim
  · exact f.distinct_k hx hy eq
  · exact f.distinct_h hx hy eq

end ErdosStraus.Mixed.Seed
