module

public import ErdosStraus.TowerRow

/-!
Separation in size. Even after multiplying the parts by an integer from
one to L, the old parts lie below the next exponent's first possible
part. At one exponent the a-column stays below the b and c columns.
-/
public section
namespace ErdosStraus.Tower

structure Choice (p L v n : ℕ) where
  q : ℕ
  u : ℕ
  prime : p.Prime
  pos : 0 < L
  wide : L < v
  exponent : 0 < n
  good : Admissible p L v (base p n) q
  factor : q*u = v*p+1

namespace Choice
variable {p m n N L v s t : ℕ} (d : Choice p L v n)

@[expose] def row : Row := make p L v (base p n) d.q

theorem data : Data p L v (base p n) d.q d.row :=
  make_data d.pos (d.pos.trans d.wide) d.good

theorem ordered : 0 < d.row.a ∧ d.row.a < d.row.b ∧ d.row.b < d.row.c ∧
    d.row.b < p*d.row.a :=
  d.data.ordered d.good d.pos (lt_of_le_of_lt d.pos d.wide) d.factor

theorem represents (e : m*s = L) : (d.row.scale s).Represents p m n :=
  (d.data.scale e).represents d.good d.prime d.pos (lt_of_le_of_lt d.pos d.wide) d.exponent

theorem expanded : L*d.row.c = base p n*d.u+(v*p+1) :=
  d.data.expanded (d.good.small d.pos).1 d.factor

theorem bounds (j : Column) :
    s*d.row.a ≤ (d.row.scale s).entry j ∧ (d.row.scale s).entry j ≤ s*d.row.c := by
  obtain ⟨_,ab,bc,_⟩ := d.ordered
  have ac := Nat.mul_le_mul_left s (ab.trans bc).le
  cases j
  · exact ⟨le_rfl,ac⟩
  · exact ⟨Nat.mul_le_mul_left _ ab.le,Nat.mul_le_mul_left _ bc.le⟩
  · exact ⟨ac,le_rfl⟩

theorem below (hs : s ≤ L) (j : Column) : L*(d.row.scale s).entry j < p^(n+1) := by
  have ge : p ≤ p^n := Nat.le_self_pow d.exponent.ne' _
  have large := ((d.good.small d.pos).2.1.le.trans ge)
  have lim := (d.good.cofactor d.pos d.factor).2
  have two : base p n+d.q ≤ 2*p^n := by have := base_le (n := n) d.prime.pos; omega
  calc
    L*(d.row.scale s).entry j ≤ L*(s*d.row.c) := Nat.mul_le_mul_left _ (d.bounds _).2
    _ = s*((base p n+d.q)*d.u) := by
      rw [mul_left_comm,d.expanded,add_mul,d.factor]
    _ ≤ L*(2*p^n*d.u) := Nat.mul_le_mul hs (Nat.mul_le_mul_right _ two)
    _ = p^n*(2*L*d.u) := by ring
    _ < p^(n+1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left lim (pow_pos d.prime.pos _)

theorem above (hn : 2 ≤ n) (hs : 0 < s) (j : Column) :
    p^n ≤ L*(d.row.scale s).entry j := by
  apply le_trans _ (Nat.mul_le_mul_left L
    ((Nat.le_mul_of_pos_left d.row.a hs).trans (d.bounds j).1))
  rw [d.data.start,base,ite_eq_right (by omega)]
  omega

theorem earlier (e : Choice p L v N) (lt : n < N) (hs : s ≤ L) (ht : 0 < t) (j k : Column) :
    (d.row.scale s).entry j < (e.row.scale t).entry k := by
  apply lt_of_mul_lt_mul_left' (a := L)
  calc
    _ < p^(n+1) := d.below hs j
    _ ≤ p^N := Nat.pow_le_pow_right d.prime.pos lt
    _ ≤ _ := e.above (by have := d.exponent; omega) ht k

theorem separate (e : Choice p L v n) (hs : s ≤ L) (ht : 0 < t) :
    s*d.row.a < t*e.row.b ∧ s*d.row.a < t*e.row.c := by
  have eq : v*L*e.row.b = base p n*e.u+(v*p+1) := by
    rw [mul_comm v,mul_assoc,e.data.ratio,e.expanded]
  have lim := (e.good.cofactor e.pos e.factor).1
  have lt : s*d.row.a < e.row.b := by
    apply lt_of_mul_lt_mul_left' (a := v*L)
    calc
      v*L*(s*d.row.a) = base p n*(v*s)+v*(s*d.q) := by rw [← show
          v*s*(L*d.row.a) = v*L*(s*d.row.a) by ring,d.data.start]; ring
      _ < base p n*e.u+(v*p+1) := by
        have small := (Nat.mul_le_mul_right d.q hs).trans (show L*d.q ≤ p by
          have := d.good.2.1; omega)
        exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left v hs).trans lim.le))
          ((Nat.mul_le_mul_left v small).trans_lt (Nat.lt_succ_self _))
      _ = _ := eq.symm
  exact ⟨lt.trans_le (Nat.le_mul_of_pos_left _ ht),
    (lt.trans e.ordered.2.2.1).trans_le (Nat.le_mul_of_pos_left _ ht)⟩

end Choice
end ErdosStraus.Tower
