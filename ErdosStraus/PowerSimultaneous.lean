module

public import ErdosStraus.PowerReserve
public import ErdosStraus.PowerRows
import Mathlib.Tactic.Choose

/-!
Choose solutions at every sufficiently large power of a fixed base at
once. Across the entire collection, no two distinct triples share even
one denominator after stripping the prime factors of the base.
-/
public section
namespace ErdosStraus.Powers
variable {B b h m A C E U t M P n s r K : ℕ} {S : Finset ℕ}

private theorem distinct_residue (bb : 1 < b) (hr : 1 < r) (hs : s ≤ U) (dv : r ∣ b^s+1) :
    ¬r ≡ 1 [MOD b^(U+2)] := by
  have small := Nat.le_of_dvd (by omega) dv
  have v : b^s ≤ b^U := Nat.pow_le_pow_right (by omega) hs
  have big : b^U*4 ≤ b^(U+2) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ b from bb) 2)
  have bound : r < b^(U+2) := by omega
  intro rem
  exact hr.ne' (rem.eq_of_lt_of_lt bound (hr.trans bound))

private theorem choices_at (bb : 1 < b) (hh : 0 < h) (ha : 0 < A) (hc : 0 < C)
    (he : 0 < E) (val : (b^h)^n = C*P)
    (hs : 0 < s) (dr : r ∣ b^s+1) (rem : A ∣ P+r) (nr : ¬r ≡ 1 [MOD b^E])
    (ho : Odd M) (depth : E ≤ s*M) (room : b^(s*M+1) ∣ P)
    (idx : ∀ e ∈ S, Index e ∧ e ∣ M) (le : K ≤ 2^(S.card+1-A*b^E)) :
    ∃ R : Fin K → Choice b h A C E n, Function.Injective (fun i => (R i).k) := by
  have hx : 1 < b^s := bb.trans_le (Nat.le_self_pow hs.ne' _)
  obtain ⟨k,inj,div,res⟩ := many_divisors_mod (Nat.mul_pos ha (pow_pos (by omega : 0 < b) E))
    hx ho dr idx
  have sum (i) : A ∣ P+k i :=
    ((((res i).of_dvd (dvd_mul_right _ _)).add_left P).dvd_iff (dvd_refl A)).mpr rem
  have non (i) : ¬k i ≡ 1 [MOD b^E] :=
    fun eq => nr (((res i).of_dvd (dvd_mul_left _ _)).symm.trans eq)
  choose a aspec using sum
  choose c cspec using div
  obtain ⟨l,hl⟩ := room
  have split : P = b*l*b^(s*M) := by rw [hl,pow_succ]; ring
  let row (i : Fin K) : Choice b h A C E n :=
    ⟨P,b*l,s*M,k (Fin.castLE le i),a (Fin.castLE le i),c (Fin.castLE le i),
      bb,hh,hc,he,depth,val,split,dvd_mul_right _ _,(aspec _).symm,
      by rw [pow_mul]; exact (cspec _).symm,non _⟩
  refine ⟨row,?_⟩
  intro i j eq
  have same := congrArg Fin.val (inj eq)
  exact Fin.ext same

private theorem choices_above (bb : 1 < b) (hh : 0 < h) (ha : 0 < A)
    (hc : 0 < C) (dc : C ∣ b^t) (co : b.Coprime A)
    (seeds : ∀ P : ℕ, P.Coprime A → ∃ s r : ℕ, 0 < s ∧ s ≤ U ∧ 1 < r ∧
      r ∣ b^s+1 ∧ A ∣ P+r)
    (ho : Odd M) (hn : (t+1+U)*M ≤ n) (deep : U+2 ≤ M)
    (idx : ∀ e ∈ S, Index e ∧ e ∣ M) (le : K ≤ 2^(S.card+1-A*b^(U+2))) :
    ∃ R : Fin K → Choice b h A C (U+2) n, Function.Injective (fun i => (R i).k) := by
  have room : t+(U*M+1) ≤ h*n := by
    have := Nat.le_mul_of_pos_left n hh
    have := Nat.le_mul_of_pos_right (t+1) (by omega : 0 < M)
    rw [add_mul (t+1)] at hn
    omega
  have dv : C*b^(U*M+1) ∣ b^(h*n) := dvd_trans
    (Nat.mul_dvd_mul dc (dvd_refl _)) (by rw [← pow_add]; exact pow_dvd_pow _ room)
  obtain ⟨l,hl⟩ := dv
  let P := b^(U*M+1)*l
  have val : (b^h)^n = C*P := by rw [← pow_mul,hl,mul_assoc]
  have cp : P.Coprime A := Nat.Coprime.coprime_dvd_left
    (show P ∣ (b^h)^n by rw [val]; exact dvd_mul_left _ _) ((co.pow_left _).pow_left _)
  obtain ⟨s,r,hs,lo,hr,d,rem⟩ := seeds P cp
  have ds : b^(s*M+1) ∣ P := dvd_trans
    (pow_dvd_pow _ (Nat.add_le_add_right (Nat.mul_le_mul_right M lo) 1))
    (dvd_mul_right _ _)
  exact choices_at bb hh ha hc (by omega) val hs d rem (distinct_residue bb hr lo d)
    ho (deep.trans (Nat.le_mul_of_pos_left _ hs)) ds idx le

/-- At every sufficiently large exponent n, 2^(2^k) triples, where
k=floor(log₂ n)/[floor(log₂ floor(log₂ n))+1] rounded down minus three.
The sets of parts prime to B of *different* triples are disjoint over
all exponents, including different triples at a single exponent. -/
theorem simultaneous_powers (hb : 1 < B) (hm : 0 < m) :
    Across B m (fun n => 2^(2^(subsetDimension n))) := by
  obtain ⟨b,h,bb,ns,hh,base⟩ := nonsquare_base hb
  obtain ⟨C,A,t,hc,ha,cm,dc,co⟩ := reduce_numerator b m hm
  obtain ⟨U,_,seeds⟩ := bounded_seed bb ns ha co
  let G := 2*(U+2)+1
  have og : Odd G := ⟨U+2,rfl⟩
  obtain ⟨n₀,bound⟩ := reserve_indices ((t+1+U)*G) (A*b^(U+2))
  rw [base,cm]
  apply across_of_choices (n₀ := n₀) (E := U+2)
  intro n hn
  obtain ⟨M,odd,room,S,card,idx⟩ := bound n hn
  rw [mul_assoc] at room
  have mp : 0 < M := by rcases odd with ⟨v,eq⟩; omega
  have deep : U+2 ≤ G*M := (show U+2 ≤ G by unfold G; omega).trans
    (Nat.le_mul_of_pos_right _ mp)
  exact choices_above bb hh ha hc dc co seeds (og.mul odd) room deep
    (S := S) (fun e he => ⟨(idx e he).1,dvd_trans (idx e he).2 (dvd_mul_left _ _)⟩)
    (Nat.pow_le_pow_right (by decide) (by omega))

end ErdosStraus.Powers
