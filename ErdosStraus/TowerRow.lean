module

public import ErdosStraus.Tower

/-!
The cofactor u = (vp+1)/q satisfies vL < u < p/(2L).
These inequalities separate the columns and separate successive exponents.
-/
public section
namespace ErdosStraus.Tower
variable {p m L v n q X u : ℕ} {r : Row}

theorem base_pos (hp : 0 < p) : 0 < base p n := by
  unfold base
  split <;> positivity

theorem base_le (hp : 0 < p) : base p n ≤ p^n := by
  unfold base
  split
  · exact Nat.one_le_iff_ne_zero.mpr (pow_pos hp _).ne'
  · exact le_rfl

theorem base_dvd (hn : 2 ≤ n) : p ∣ base p n := by
  rw [base,ite_eq_right (by omega)]
  exact dvd_pow_self _ (by omega)

theorem Admissible.small (ad : Admissible p L v X q) (hl : 0 < L) :
    0 < q ∧ q+1 < p ∧ v < q ∧ L < q := by
  obtain ⟨lo,hi,_⟩ := ad
  have g := Nat.le_mul_of_pos_left q hl
  have h := Nat.le_mul_of_pos_left (v+1) (show 0 < 2*L by omega)
  have j := Nat.le_mul_of_pos_right (2*L) (show 0 < v+1 by omega)
  omega

theorem Admissible.cofactor (ad : Admissible p L v X q) (hl : 0 < L)
    (hu : q*u = v*p+1) : v*L < u ∧ 2*L*u < p := by
  obtain ⟨qp,ql,_,_⟩ := ad.small hl
  obtain ⟨lo,hi,_⟩ := ad
  constructor
  · apply lt_of_mul_lt_mul_left' (a := q)
    calc
      q*(v*L) = v*(L*q) := by ring
      _ ≤ v*p := Nat.mul_le_mul_left _ (by omega)
      _ < q*u := by omega
  · apply lt_of_mul_lt_mul_left' (a := q)
    calc
      q*(2*L*u) = 2*L*(v*p+1) := by rw [← hu]; ring
      _ ≤ 2*L*((v+1)*p) := Nat.mul_le_mul_left _ (by rw [add_mul,one_mul]; omega)
      _ = 2*L*(v+1)*p := by ring
      _ < q*p := Nat.mul_lt_mul_of_pos_right lo (by omega)

theorem Admissible.free (ad : Admissible p L v (base p n) q)
    (hp : p.Prime) (hl : 0 < L) (hn : 0 < n) : p.Coprime (base p n+q) := by
  obtain ⟨pq,lt,_,_⟩ := ad.small hl
  apply hp.coprime_iff_not_dvd.mpr
  by_cases h : n = 1
  · rw [base,ite_eq_left h]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  intro dv
  exact Nat.not_dvd_of_pos_of_lt pq (by omega : q < p)
    ((Nat.dvd_add_iff_right (base_dvd (p := p) (n := n) (by omega))).mpr dv)

theorem Data.ordered (d : Data p m v X q r) (ad : Admissible p L v X q)
    (hl : 0 < L) (hv : 1 < v) (hu : q*u = v*p+1) :
    0 < r.a ∧ r.a < r.b ∧ r.b < r.c ∧ r.b < p*r.a := by
  obtain ⟨l,h⟩ := ad.cofactor hl hu
  obtain ⟨qp,_,_,_⟩ := ad.small hl
  have av := Nat.pos_of_mul_pos_left (show 0 < m*r.a by rw [d.start]; omega)
  have vu := lt_of_le_of_lt (Nat.le_mul_of_pos_right v hl) l
  have ab : r.a < r.b := by
    apply lt_of_mul_lt_mul_left' (a := v)
    rw [d.ratio,d.last qp hu,mul_comm v]
    exact Nat.mul_lt_mul_of_pos_left vu av
  have bc : r.b < r.c := by
    rw [← d.ratio]
    exact (Nat.mul_lt_mul_of_pos_right hv (av.trans ab)).trans_eq' (one_mul _)
  have up := lt_of_le_of_lt (Nat.le_mul_of_pos_left u (show 0 < 2*L by omega)) h
  refine ⟨av,ab,bc,bc.trans ?_⟩
  rw [d.last qp hu,mul_comm p]
  exact Nat.mul_lt_mul_of_pos_left up av

theorem Data.represents (d : Data p m v (base p n) q r)
    (ad : Admissible p L v (base p n) q) (hp : p.Prime) (hl : 0 < L)
    (hv : 1 < v) (hn : 0 < n) : r.Represents p m n := by
  obtain ⟨u,hu⟩ := ad.2.2.1
  obtain ⟨pa,ab,bc,bp⟩ := d.ordered ad hl hv hu.symm
  have ca := ad.free hp hl hn
  rw [← d.start] at ca
  have ca := (Nat.coprime_mul_iff_right.mp ca).2
  have cu : p.Coprime u := by
    have cp : p.Coprime (v*p+1) :=
      (Nat.coprime_mul_right_add_right _ _ _).mpr (Nat.coprime_one_right _)
    rw [hu] at cp
    exact (Nat.coprime_mul_iff_right.mp cp).2
  have cc : p.Coprime r.c := by
    rw [d.last (ad.small hl).1 hu.symm]
    exact ca.mul_right cu
  have cb := (Nat.coprime_mul_iff_right.mp
    (show p.Coprime (v*r.b) by rwa [d.ratio])).2
  refine ⟨fun j => ?_,?_,?_⟩
  · cases j
    · exact ca
    · exact cb
    · exact cc
  · intro h
    have ha := d.start
    rw [base,ite_eq_left h] at ha
    exact ⟨pa.trans ab,bp,Nat.mul_lt_mul_of_pos_left (ab.trans bc) hp.pos,
      prime_identity ha d.ratio d.finish⟩
  · intro h
    have he : p^n = p*p^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hn]
    have ha := d.start
    rw [base,ite_eq_right (by omega),he] at ha
    rw [he]
    refine ⟨pa, ab.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)), ?_,
      power_identity ha d.ratio d.finish⟩
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left bc (pow_pos hp.pos (n-1)))
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hp.pos)

end ErdosStraus.Tower
