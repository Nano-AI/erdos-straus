module

public import ErdosStraus.ProductDensity
import ErdosStraus.Exhaustive

/-! A single integer d parametrizes a strictly ordered Type I triple at fixed
prime p ≡ 1 modulo 4. The key uniqueness step uses descent across shifts. -/
public section
namespace ErdosStraus

/-- Exactly one denominator is divisible by p. For the sorted solutions here
x < p follows from the equation. We do not assume which of y,z contains p. -/
@[expose] def TypeITriple (p x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ 4*x*y*z = p*(y*z+x*z+x*y) ∧
    ((p ∣ y ∧ ¬p ∣ z) ∨ (¬p ∣ y ∧ p ∣ z))

/-- Division-free form of k=(x+pd)/q, y=xk/d and z=pk. -/
@[expose] def ProductRep (p d x y z : ℕ) : Prop :=
  ∃ q k : ℕ, 2 < q ∧ q < p ∧ 4*x = p+q ∧ d ∣ x^2 ∧ q ∣ 4*d+1 ∧
    q*k = x+p*d ∧ d*y = x*k ∧ z = p*k

private theorem product_congr {p d q x : ℕ} (hs : 4*x=p+q) (cop : q.Coprime 4) :
    q ∣ x+p*d ↔ q ∣ p*(4*d+1) := by
  have eq : 4*(x+p*d) = p*(4*d+1)+q := by
    rw [mul_add,hs]; ring
  have dvd : q ∣ 4*(x+p*d) ↔ q ∣ p*(4*d+1) := by
    rw [eq,← Nat.dvd_add_iff_left (dvd_refl q)]
  constructor
  · exact fun h => dvd.mp (Nat.dvd_mul_left_of_dvd h 4)
  · intro h
    have h4 := dvd.mpr h
    exact cop.dvd_of_dvd_mul_left h4

private theorem product_four {p x q : ℕ} (one : p%4 = 1) (hs : 4*x=p+q) : q.Coprime 4 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have mod4 : q%4 = 3 := by omega
  rw [Nat.gcd_comm,Nat.gcd_rec 4 q,mod4]
  decide

private theorem product_order {p d k x w : ℕ} (xp : x < p)
    (hd : 0 < d) (hk : 0 < k) (eq : d*w=x*k) : w < p*k := by
  exact (Nat.le_mul_of_pos_left w hd).trans_lt (eq.trans_lt (Nat.mul_lt_mul_of_pos_right xp hk))

theorem product_rep_exists {p d : ℕ} (hp : p.Prime) (hit : AtProduct d p) :
    ∃ x y z, ProductRep p d x y z := by
  obtain ⟨one,q,x,hq,lt,hs,dv,h⟩ := hit
  obtain ⟨k,hk⟩ := (product_congr hs (product_four one hs)).mpr (Nat.dvd_mul_left_of_dvd h p)
  have co : d.Coprime q := by
    have c := (Nat.coprime_mul_iff_right.mp (shift_coprime hp (by omega) lt hs)).2
    exact (Nat.Coprime.coprime_dvd_right dv (c.pow_right 2)).symm
  have dy : d ∣ x*k := by
    apply co.dvd_of_dvd_mul_left
    rw [mul_left_comm,← hk,mul_add,← sq]
    exact dvd_add dv (Nat.dvd_mul_left_of_dvd (dvd_mul_left _ _) _)
  obtain ⟨y,hy⟩ := dy
  exact ⟨x,y,p*k,q,k,hq,lt,hs,dv,h,hk.symm,hy.symm,rfl⟩

theorem product_rep_triple {p d x y z : ℕ} (hp : p.Prime) (rep : ProductRep p d x y z) :
    TypeITriple p x y z := by
  obtain ⟨q,k,hq,lt,hs,dv,_,hk,hy,rfl⟩ := rep
  have hx : 0 < x := by omega
  have hd := Nat.pos_of_dvd_of_pos dv (by positivity)
  have kp : 0 < k := Nat.pos_of_mul_pos_left (show 0 < q*k by omega)
  have dk : d < k := Nat.lt_of_mul_lt_mul_left (a := q)
    ((Nat.mul_lt_mul_of_pos_right lt hd).trans_le (by omega))
  have xy : x < y := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [hy,mul_comm d]
    exact Nat.mul_lt_mul_of_pos_left dk hx
  have np := Nat.not_dvd_of_pos_of_lt hx (by omega : x < p)
  have npk : ¬p ∣ k := fun h =>
    np ((Nat.dvd_add_iff_left (dvd_mul_right p d)).mpr (hk ▸ Nat.dvd_mul_left_of_dvd h q))
  have npy : ¬p ∣ y := fun h =>
    (hp.dvd_mul.mp (show p ∣ x*k by rw [← hy]; exact Nat.dvd_mul_left_of_dvd h _)).elim np npk
  refine ⟨hx,xy,product_order (by omega) hd kp hy,?_,.inr ⟨npy,dvd_mul_right _ _⟩⟩
  calc
    _ = p*(y*(p*k)+y*(q*k)) := by rw [hs]; ring
    _ = p*(y*(p*k)+x*y+(d*y)*p) := by rw [hk]; ring
    _ = _ := by rw [hy]; ring

private theorem recover {p x q w z : ℕ} (hp : p.Prime) (one : p%4 = 1)
    (hx : 0 < x) (xp : x < p) (xw : x < w) (xz : x < z) (hs : 4*x=p+q)
    (curve : q*w*z = p*x*(w+z)) (nw : ¬p ∣ w) (dz : p ∣ z) :
    w < z ∧ ∃ d, ProductRep p d x w z := by
  obtain ⟨k,rfl⟩ := dz
  have kp := Nat.pos_of_mul_pos_left (hx.trans xz)
  have hw := hx.trans xw
  have eq : q*k*w = x*w + p*(x*k) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = q*w*(p*k) := by ring
      _ = _ := by rw [curve]; ring
  have lt : x < q*k := by
    have pos := Nat.mul_pos hp.pos (Nat.mul_pos hx kp)
    exact Nat.lt_of_mul_lt_mul_right (a := w) (by omega)
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le lt.le
  rw [he,add_mul] at eq
  have ew : e*w = p*(x*k) := Nat.add_left_cancel eq
  obtain ⟨d,rfl⟩ := (hp.dvd_mul.mp (show p ∣ e*w from ⟨_,ew⟩)).resolve_right nw
  have hd : 0 < d := Nat.pos_of_mul_pos_left (show 0 < p*d by omega)
  rw [mul_assoc] at ew
  have wy := Nat.eq_of_mul_eq_mul_left hp.pos ew
  have dk : d < k := by
    apply Nat.lt_of_mul_lt_mul_left (a := x)
    rw [← wy,mul_comm x]
    exact Nat.mul_lt_mul_of_pos_left xw hd
  have qlt : q < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    have := Nat.mul_le_mul_left p dk
    rw [Nat.mul_succ] at this
    omega
  have dx : d ∣ x^2 := by
    have mul : d ∣ x*k := ⟨_,wy.symm⟩
    have dv := Nat.dvd_mul_left_of_dvd mul q
    rw [mul_left_comm q,he,mul_add,← sq] at dv
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd (dvd_mul_left d p) x)).mpr dv
  have dq := ((product_congr hs (product_four one hs)).mp (show q ∣ x+p*d from ⟨k,he.symm⟩))
  have cop := (Nat.coprime_mul_iff_right.mp (shift_coprime hp (by omega) qlt hs)).1
  exact ⟨product_order xp hd kp wy,d,q,k,by omega,qlt,hs,dx,cop.dvd_of_dvd_mul_left dq,he,wy,rfl⟩

/-- No shift bound is imposed on the input triple. Its largest denominator
must be the multiple of p, and its shift is automatically below p. -/
theorem typeI_triple_product {p x y z : ℕ} (hp : p.Prime) (one : p%4 = 1)
    (tr : TypeITriple p x y z) : ∃ d, ProductRep p d x y z := by
  obtain ⟨hx,xy,yz,eq,t⟩ := tr
  obtain ⟨low,high⟩ := sorted_first_bounds hp.pos hx xy.le yz.le eq
  obtain ⟨q,hs⟩ := Nat.exists_eq_add_of_le low.le
  have curve := slice_equation hs eq
  rcases t with ⟨dy,nz⟩|⟨ny,dz⟩
  · have no := recover hp one hx (by omega) (xy.trans yz) xy hs (by
      rw [mul_right_comm,add_comm z]; exact curve) nz dy
    exact (not_lt_of_ge yz.le no.1).elim
  · exact (recover hp one hx (by omega) xy (xy.trans yz) hs curve ny dz).2

theorem product_rep_unique {p d x y z X Y Z : ℕ} (one : p%4 = 1)
    (a : ProductRep p d x y z) (b : ProductRep p d X Y Z) : x = X ∧ y = Y ∧ z = Z := by
  obtain ⟨q,k,hq,_,hs,dx,dq,hk,hy,rfl⟩ := a
  obtain ⟨v,l,_,_,hs',dX,dv,hl,hY,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := typeI_shift_unique one hs hs' dx dX dq dv
  have kl := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (hk.trans hl.symm)
  subst l
  have hd := Nat.pos_of_dvd_of_pos dx (pow_pos (by omega) 2)
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hd (hy.trans hY.symm),rfl⟩

theorem typeI_product_unique {p d e x y z : ℕ} (hp : p.Prime)
    (a : ProductRep p d x y z) (b : ProductRep p e x y z) : d = e := by
  obtain ⟨q,k,_,_,hs,_,_,hk,_,rfl⟩ := a
  obtain ⟨v,l,_,_,hs',_,_,hl,_,eq⟩ := b
  obtain rfl := Nat.eq_of_mul_eq_mul_left hp.pos eq
  obtain rfl := show q = v by omega
  exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel (hk.symm.trans hl))

/-- All admissible products d are in one-to-one correspondence with all
strictly ordered representations having exactly one multiple of p. -/
noncomputable def productTripleEquiv {p : ℕ} (hp : p.Prime) (one : p%4 = 1) :
    {d : ℕ // AtProduct d p} ≃ {t : ℕ × ℕ × ℕ // TypeITriple p t.1 t.2.1 t.2.2} := by
  let R := fun (d : {d : ℕ // AtProduct d p})
      (t : {t : ℕ × ℕ × ℕ // TypeITriple p t.1 t.2.1 t.2.2}) =>
    ProductRep p d.val t.val.1 t.val.2.1 t.val.2.2
  have forward (d) : ∃ t, R d t := by
    obtain ⟨x,y,z,rep⟩ := product_rep_exists hp d.property
    exact ⟨⟨(x,y,z),product_rep_triple hp rep⟩,rep⟩
  have back (t) : ∃ d, R d t := by
    obtain ⟨d,rep⟩ := typeI_triple_product hp one t.property
    have hit : AtProduct d p := by
      obtain ⟨q,k,hq,lt,hs,dx,dq,_⟩ := rep
      exact ⟨one,q,_,hq,lt,hs,dx,dq⟩
    exact ⟨⟨d,hit⟩,rep⟩
  exact {
    toFun := fun d => (forward d).choose
    invFun := fun t => (back t).choose
    left_inv := fun d => Subtype.ext
      (typeI_product_unique hp (back (forward d).choose).choose_spec (forward d).choose_spec)
    right_inv := fun t => by
      have e := product_rep_unique one (forward (back t).choose).choose_spec (back t).choose_spec
      exact Subtype.ext (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  }

end ErdosStraus
