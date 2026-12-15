module

public import ErdosStraus.SplitClasses
public import ErdosStraus.TypeIIWindow

/-! The Type II marking rules. A reduced ratio removes the choice of
scale and the final strict inequality puts the multiples of p in order. -/
public section
namespace ErdosStraus.Batch

@[expose] def TypeIITriple (p x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ 4*x*y*z = p*(y*z+x*z+x*y) ∧ p ∣ y ∧ p ∣ z

@[ext] structure SplitMark where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

namespace SplitMark

@[expose] def s (m : SplitMark) : ℕ := m.a*m.b*m.c
@[expose] def e (m : SplitMark) : ℕ := m.a^2*m.c
@[expose] def f (m : SplitMark) : ℕ := m.b^2*m.c

@[expose] def Valid (m : SplitMark) (p : ℕ) : Prop :=
  0 < m.s ∧ m.a.Coprime m.b ∧ 2*m.s < p ∧ 4*m.s-1 ∣ p+4*m.e ∧
    (4*m.s-1)*m.s < p*m.f+m.s

/-- Equations for the first denominator and the two ordered multiples. -/
@[expose] def Rep (m : SplitMark) (p x y z : ℕ) : Prop :=
  y = p*m.s ∧ ∃ Z : ℕ, z = p*Z ∧ (4*m.s-1)*x = p*m.s+m.e ∧
    (4*m.s-1)*Z = p*m.f+m.s

theorem product (m : SplitMark) : m.e*m.f = m.s^2 := by unfold e f s; ring

theorem realize {m : SplitMark} {p : ℕ} (hp : 0 < p) (v : m.Valid p) :
    ∃ x y z, TypeIITriple p x y z ∧ m.Rep p x y z := by
  obtain ⟨hs,_,small,dv,large⟩ := v
  obtain ⟨x,Z,hx,_,e1,e2,eq⟩ := split_from_factors hp hs m.product dv
  have tz : m.s < Z := Nat.lt_of_mul_lt_mul_left (large.trans_eq e2.symm)
  have le : m.e ≤ m.s^2 := Nat.le_of_dvd (pow_pos hs 2) ⟨_,m.product.symm⟩
  have xp : x < p := by
    have h := Nat.mul_lt_mul_of_pos_right small hs
    have lo := Nat.mul_le_mul_right p (show 3*m.s ≤ 4*m.s-1 by omega)
    rw [pow_two] at le
    rw [mul_assoc] at h
    rw [mul_assoc,mul_comm m.s p] at lo
    exact Nat.lt_of_mul_lt_mul_left (show (4*m.s-1)*x < (4*m.s-1)*p by omega)
  refine ⟨x,p*m.s,p*Z,⟨hx,xp.trans_le (Nat.le_mul_of_pos_right p hs),
    Nat.mul_lt_mul_of_pos_left tz hp,eq,dvd_mul_right _ _,dvd_mul_right _ _⟩,rfl,Z,rfl,e1,e2⟩

theorem recover {p x y z : ℕ} (hp : p.Prime) (one : p%4 = 1)
    (tr : TypeIITriple p x y z) : ∃ m : SplitMark, m.Valid p ∧ m.Rep p x y z := by
  obtain ⟨hx,xy,yz,eq,⟨t,rfl⟩,⟨Z,rfl⟩⟩ := tr
  have ht := Nat.pos_of_mul_pos_left (hx.trans xy)
  have tz := Nat.lt_of_mul_lt_mul_left yz
  obtain ⟨q,e,f,hq,_,prod,dv,ex,ez,lt⟩ := typeII_split_data hp one hx ht tz eq
  have low := Nat.mul_le_mul_right (2*t-1) (show 3 ≤ q by omega)
  have high := Nat.mul_lt_mul_of_pos_left tz (show 0 < 4*t-1 by omega)
  rw [ez] at high
  obtain ⟨a,b,c,_,_,_,cop,et,ee,ef⟩ := split_parameters ht prod
  refine ⟨⟨a,b,c⟩,?_⟩
  simp only [Valid,Rep,s,SplitMark.e,SplitMark.f,← et,← ee,← ef]
  exact ⟨⟨ht,cop,by omega,⟨q,dv.symm⟩,high⟩,trivial,Z,rfl,ex,ez⟩

theorem unique_triple {m : SplitMark} {p x y z X Y Z : ℕ} (v : m.Valid p)
    (a : m.Rep p x y z) (b : m.Rep p X Y Z) : x = X ∧ y = Y ∧ z = Z := by
  obtain ⟨rfl,k,rfl,ex,ez⟩ := a
  obtain ⟨rfl,l,rfl,eX,eZ⟩ := b
  have pos : 0 < 4*m.s-1 := by have := v.1; omega
  exact ⟨Nat.eq_of_mul_eq_mul_left pos (ex.trans eX.symm),rfl,
    congrArg (p * ·) (Nat.eq_of_mul_eq_mul_left pos (ez.trans eZ.symm))⟩

/-- The quotient e/s = a/b in lowest terms fixes a, b and then c. -/
theorem unique_row {m n : SplitMark} {p : ℕ} (u : m.Valid p) (v : n.Valid p)
    (es : m.s = n.s) (ee : m.e = n.e) : m = n := by
  have ratio (r : SplitMark) : r.s*r.a = r.e*r.b := by unfold s e; ring
  have cross : m.a*n.b = n.a*m.b := by
    apply Nat.eq_of_mul_eq_mul_left u.1
    calc
      _ = m.e*m.b*n.b := by rw [← mul_assoc,ratio]
      _ = n.e*n.b*m.b := by rw [ee,mul_right_comm]
      _ = _ := by rw [← ratio,es,mul_assoc]
  have ea : m.a = n.a := by
    apply Nat.dvd_antisymm
    · exact u.2.1.dvd_of_dvd_mul_right ⟨n.b,cross.symm⟩
    · exact v.2.1.dvd_of_dvd_mul_right ⟨m.b,cross⟩
  rw [ea] at cross
  have mulpos : 0 < n.a*n.b := Nat.pos_of_mul_pos_right v.1
  have eb := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right mulpos) cross.symm
  unfold s at es
  rw [ea,eb] at es
  exact SplitMark.ext ea eb (Nat.eq_of_mul_eq_mul_left mulpos es)

theorem unique {m n : SplitMark} {p x y z : ℕ} (hp : 0 < p) (u : m.Valid p) (v : n.Valid p)
    (a : m.Rep p x y z) (b : n.Rep p x y z) : m = n := by
  obtain ⟨ey,_,_,ex,_⟩ := a
  obtain ⟨eY,_,_,eX,_⟩ := b
  have es := Nat.eq_of_mul_eq_mul_left hp (ey.symm.trans eY)
  rw [es] at ex
  exact unique_row u v es (Nat.add_left_cancel (ex.symm.trans eX))

end SplitMark

/-- All valid Type II marks, counted once, are in bijection with all
strictly ordered solutions having two multiples of p. -/
noncomputable def splitMarkEquiv {p : ℕ} (hp : p.Prime) (one : p%4 = 1) :
    {m : SplitMark // m.Valid p} ≃ {t : ℕ × ℕ × ℕ // TypeIITriple p t.1 t.2.1 t.2.2} := by
  let R := fun (m : {m : SplitMark // m.Valid p})
      (t : {t : ℕ × ℕ × ℕ // TypeIITriple p t.1 t.2.1 t.2.2}) =>
    m.val.Rep p t.val.1 t.val.2.1 t.val.2.2
  have forward (m) : ∃ t, R m t := by
    obtain ⟨x,y,z,tr,rep⟩ := SplitMark.realize hp.pos m.property
    exact ⟨⟨(x,y,z),tr⟩,rep⟩
  have back (t) : ∃ m, R m t := by
    obtain ⟨m,v,rep⟩ := SplitMark.recover hp one t.property
    exact ⟨⟨m,v⟩,rep⟩
  exact {
    toFun := fun m => (forward m).choose
    invFun := fun t => (back t).choose
    left_inv := fun m => Subtype.ext
      (SplitMark.unique hp.pos (back (forward m).choose).choose.property m.property
        (back (forward m).choose).choose_spec (forward m).choose_spec)
    right_inv := fun t => by
      have e := SplitMark.unique_triple (back t).choose.property
        (forward (back t).choose).choose_spec (back t).choose_spec
      exact Subtype.ext (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  }

end ErdosStraus.Batch
