module

public import ErdosStraus.BatchTree
public import ErdosStraus.ProductSearch
public import ErdosStraus.ProductTriple

/-! Canonical Type I marks in the interval sieve. Only the small divisor
is used for the test. An inverse mark is allowed only for a large shift. -/
public section
namespace ErdosStraus.Batch

/-- A row, a small divisor and the choice of progression. -/
@[ext] structure ProductMark where
  M : ℕ
  D : ℕ
  w : ℕ
  inv : Bool
  deriving DecidableEq

namespace ProductMark

@[expose] def s (m : ProductMark) : ℕ := m.M*m.D
@[expose] def d (m : ProductMark) : ℕ := m.s*m.D

/-- The two disjoint marking rules. All inequalities are strict at p. -/
@[expose] def Valid (m : ProductMark) (p : ℕ) : Prop :=
  0 < m.s ∧ Squarefree m.M ∧ 2*m.s < p ∧ Generated (4*m.d+1) (2*m.s) m.w ∧
    (if m.inv then 2*m.s*m.w < 4*m.d+1 ∧ 4*m.d+1 < p*m.w ∧ 4*m.s ∣ p*m.w+1
     else 4*m.s ∣ p+m.w)

/-- Which branch gives the actual shift q? -/
@[expose] def Picks (m : ProductMark) (q : ℕ) : Prop :=
  (q ≤ 2*m.s ∧ m.w = q ∧ m.inv = false) ∨
  (2*m.s < q ∧ q*m.w = 4*m.d+1 ∧ m.inv = true)

theorem step {m : ProductMark} (sf : Squarefree m.M)
    (hd : 0 < m.d) : squareStep m.d hd = m.s :=
  (squareStep_eq_iff_squarefree hd (show m.d = m.M*m.D^2 by unfold d s; ring)).mpr sf

theorem dpos {m : ProductMark} (pos : 0 < m.s) : 0 < m.d :=
  Nat.mul_pos pos (Nat.pos_of_mul_pos_left pos)

private theorem reverse_dvd {p s D q w : ℕ} (eq : q*w = 4*(s*D)+1) :
    4*s ∣ p+q ↔ 4*s ∣ p*w+1 := by
  have mul := dvd_mul_right (4*s) D
  have cop : (4*s).Coprime w := by
    apply Nat.coprime_of_dvd
    intro r pr dr dw
    have dv := Nat.dvd_mul_left_of_dvd dw q
    rw [eq,← mul_assoc] at dv
    exact pr.ne_one (Nat.eq_one_of_dvd_one
      ((Nat.dvd_add_iff_right (dvd_trans dr mul)).mpr dv))
  have h : (p+q)*w = 4*s*D+(p*w+1) := by rw [add_mul,eq]; ring
  rw [← cop.dvd_mul_right, h, ← Nat.dvd_add_iff_right mul]

theorem shift {m : ProductMark} {p : ℕ} (valid : m.Valid p) :
    ∃ q, q ∣ 4*m.d+1 ∧ q < p ∧ 4*m.s ∣ p+q ∧ m.Picks q := by
  obtain ⟨_,_,lt,gen,rule⟩ := valid
  obtain ⟨three,small,dv⟩ := gen.spec
  cases hinv : m.inv with
  | false =>
    simp only [hinv,Bool.false_eq_true,↓reduceIte] at rule
    exact ⟨m.w,dv,by omega,rule,.inl ⟨small,rfl,hinv⟩⟩
  | true =>
    simp only [hinv,↓reduceIte] at rule
    obtain ⟨q,hq⟩ := dv
    rw [mul_comm m.w] at hq
    obtain ⟨low,high,cond⟩ := rule
    rw [hq] at low high
    exact ⟨q,⟨_,hq⟩,Nat.lt_of_mul_lt_mul_right high,(reverse_dvd hq.symm).mpr cond,
      .inr ⟨Nat.lt_of_mul_lt_mul_right low,hq.symm,hinv⟩⟩

theorem data {m : ProductMark} {p : ℕ} (one : p%4 = 1) (h : m.Valid p) :
    ∃ q x, 2 < q ∧ q < p ∧ 4*x = p+q ∧ m.d ∣ x^2 ∧ q ∣ 4*m.d+1 ∧ m.Picks q := by
  obtain ⟨q,dv,lt,⟨r,hr⟩,pick⟩ := shift h
  have eq : 4*(m.s*r) = p+q := by rw [hr,mul_assoc]
  have hd := dpos h.1
  refine ⟨q,m.s*r,by omega,lt,eq,(squareStep_iff hd _).mpr ?_,dv,pick⟩
  rw [step h.2.1]
  exact dvd_mul_right _ _

theorem atProduct {m : ProductMark} {p : ℕ} (one : p%4 = 1) (h : m.Valid p) :
    AtProduct m.d p := by
  obtain ⟨q,x,hq,lt,eq,dx,dq,_⟩ := data one h
  exact ⟨one,q,x,hq,lt,eq,dx,dq⟩

/-- A canonical product has a valid mark, even when both factors of
4d+1 are small. In that case the direct branch alone is used. -/
theorem complete {d₀ p : ℕ} (hit : AtProduct d₀ p) :
    ∃ m : ProductMark, m.Valid p ∧ m.d = d₀ := by
  obtain ⟨one,q,x,_,lt,eq,dx,dq⟩ := id hit
  have hd := Nat.pos_of_dvd_of_pos dx (pow_pos (by omega) 2)
  have hs := (squareStep_spec hd).1
  have low := atProduct_step_lt hd hit
  obtain ⟨D,hD,deq⟩ := squareStep_split hd
  obtain ⟨M,hm⟩ := id hD
  rw [mul_comm] at hm
  have sf := (squareStep_eq_iff_squarefree hd (show d₀ = M*D^2 by
    calc
      d₀ = squareStep d₀ hd * D := deq
      _ = M*D^2 := by rw [hm]; ring)).mp hm
  have mod4 : q%4 = 3 := by omega
  have step_dv : 4*squareStep d₀ hd ∣ p+q := by
    rw [← eq]
    exact Nat.mul_dvd_mul_left _ ((squareStep_iff hd _).mp dx)
  by_cases small : q ≤ 2*squareStep d₀ hd
  · refine ⟨⟨M,D,q,false⟩,?_,?_⟩
    · simp only [Valid,d,s,← hm,← deq,Bool.false_eq_true,↓reduceIte]
      exact ⟨hs,sf,low,generated_iff.mpr ⟨mod4,small,dq⟩,step_dv⟩
    · unfold d s
      exact (congrArg (· * D) hm.symm).trans deq.symm
  · obtain ⟨w,hw⟩ := dq
    have qw : q*w = 4*(squareStep d₀ hd*D)+1 := by rw [← deq,hw]
    have sw := (short_factor hs hD (q := q) (v := w) (by rw [mul_assoc]; exact qw)).resolve_left small
    have rem := Nat.mul_mod q w 4
    rw [← hw,mod4] at rem
    have w3 : w%4 = 3 := by omega
    have wp : 0 < w := by omega
    have cond := (reverse_dvd qw).mp step_dv
    refine ⟨⟨M,D,w,true⟩,?_,?_⟩
    · simp only [Valid,d,s,← hm,← deq,↓reduceIte]
      refine ⟨hs,sf,low,generated_iff.mpr ⟨w3,sw,⟨q,by rw [hw,mul_comm q]⟩⟩,?_,?_,cond⟩
      · rw [hw]
        exact Nat.mul_lt_mul_of_pos_right (by omega) wp
      · rw [hw]
        exact Nat.mul_lt_mul_of_pos_right lt wp
    · unfold d s
      exact (congrArg (· * D) hm.symm).trans deq.symm

theorem unique {m n : ProductMark} {p : ℕ} (one : p%4 = 1)
    (a : m.Valid p) (b : n.Valid p) (eq : m.d = n.d) : m = n := by
  have es : m.s = n.s := by
    have hm := step a.2.1 (dpos a.1)
    have hn := step b.2.1 (dpos b.1)
    have congrStep {r t : ℕ} (hr : 0 < r) (ht : 0 < t) (e : r = t) :
        squareStep r hr = squareStep t ht := by subst t; rfl
    exact hm.symm.trans ((congrStep _ _ eq).trans hn)
  have ed : m.D = n.D := by
    have e := eq
    unfold d at e
    rw [es] at e
    exact Nat.eq_of_mul_eq_mul_left b.1 e
  have em : m.M = n.M := by
    unfold s at es
    rw [ed] at es
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left b.1) es
  obtain ⟨q,x,hq,_,hx,dx,dq,pm⟩ := data one a
  obtain ⟨v,y,_,_,hy,dy,dv,pn⟩ := data one b
  rw [eq] at dx dq
  obtain ⟨rfl,_⟩ := typeI_shift_unique one hx hy dx dy dq dv
  unfold Picks at pm pn
  rw [es,eq] at pm
  have hw : m.w = n.w ∧ m.inv = n.inv := by
    rcases pm with ⟨_,e,h⟩ | ⟨_,e,h⟩ <;> rcases pn with ⟨_,f,k⟩ | ⟨_,f,k⟩
    · exact ⟨e.trans f.symm,h.trans k.symm⟩
    · omega
    · omega
    · exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (e.trans f.symm),h.trans k.symm⟩
  exact ProductMark.ext em ed hw.1 hw.2

end ProductMark

/-- At a fixed eligible prime, canonical Type I marks correspond one to
one to the sorted solutions with exactly one multiple of p. -/
noncomputable def productMarkEquiv {p : ℕ} (hp : p.Prime) (one : p%4 = 1) :
    {m : ProductMark // m.Valid p} ≃ {t : ℕ × ℕ × ℕ // TypeITriple p t.1 t.2.1 t.2.2} := by
  let f : {m : ProductMark // m.Valid p} → {d : ℕ // AtProduct d p} :=
    fun m => ⟨m.val.d,ProductMark.atProduct one m.property⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).trans (productTripleEquiv hp one)
  · exact fun a b h => Subtype.ext (ProductMark.unique one a.property b.property
      (congrArg Subtype.val h))
  · intro d
    obtain ⟨m,h,eq⟩ := ProductMark.complete d.property
    exact ⟨⟨m,h⟩,Subtype.ext eq⟩

end ErdosStraus.Batch
