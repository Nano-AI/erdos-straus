module

public import ErdosStraus
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose

/-!
A divisor construction for a general fixed numerator. We will take N
to be a high power and write N=L D. A different admissible divisor of
D+1 gives three completely different denominators.
-/
public section
namespace ErdosStraus.Powers
variable {B m N D L K : ℕ}

/-- K strictly increasing triples for m/N. All 3K denominators are
distinct. The first entry of each triple is coprime to B. -/
@[expose] def Pack (B m N K : ℕ) : Prop :=
  ∃ x y z : Fin K → ℕ, Function.Injective x ∧ Function.Injective y ∧
    Function.Injective z ∧ (∀ i j, x i ≠ y j ∧ x i ≠ z j ∧ y i ≠ z j) ∧
    ∀ i, 0 < x i ∧ x i < y i ∧ y i < z i ∧ B.Coprime (x i) ∧
      m*x i*y i*z i = N*(y i*z i+x i*z i+x i*y i)

theorem Pack.solvable (pack : Pack B 4 N K) (h : 0 < K) : Solvable N := by
  obtain ⟨x,y,z,_,_,_,_,eq⟩ := pack
  let i : Fin K := ⟨0,h⟩
  obtain ⟨hx,xy,yz,_,e⟩ := eq i
  exact ⟨x i,y i,z i,hx,hx.trans xy,(hx.trans xy).trans yz,e⟩

theorem Pack.restrict {J : ℕ} (pack : Pack B m N K) (h : J ≤ K) : Pack B m N J := by
  obtain ⟨x,y,z,hx,hy,hz,cross,eq⟩ := pack
  let f : Fin J → Fin K := Fin.castLE h
  have hf : Function.Injective f := fun i j e => Fin.ext (congrArg (@Fin.val K) e)
  exact ⟨x ∘ f,y ∘ f,z ∘ f,hx.comp hf,hy.comp hf,hz.comp hf,
    fun i j => cross (f i) (f j),fun i => eq (f i)⟩

private theorem separated {x y : ℕ} (b : 1 < B) (cop : B.Coprime x)
    (dv : B ∣ L) : x ≠ L*y := by
  intro e
  rw [e] at cop
  exact b.ne' (cop.eq_one_of_dvd (dvd_trans dv (dvd_mul_right _ _)))

/-- Assume B divides both pieces of N=L D. Write m a=N+k and k c=D+1.
Then the three denominators are a, L a c, N a c. The common factor a
need not be one, but it is coprime to B. -/
theorem pack_of_divisors (b : 1 < B) (n : 0 < N) (split : N = L*D)
    (dl : B ∣ L) (dd : B ∣ D)
    (k : Fin K → ℕ) (inj : Function.Injective k)
    (dv : ∀ i, k i ∣ D+1) (res : ∀ i, m ∣ N+k i) : Pack B m N K := by
  have ld := show 0 < L*D by rwa [← split]
  have ll := Nat.pos_of_mul_pos_right ld
  have hs := Nat.pos_of_mul_pos_left ld
  have lbig := b.trans_le (Nat.le_of_dvd ll dl)
  have dbig := b.trans_le (Nat.le_of_dvd hs dd)
  have dn : B ∣ N := by rw [split]; exact dvd_trans dl (dvd_mul_right _ _)
  have co : B.Coprime (D+1) := Nat.Coprime.coprime_dvd_left dd
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  choose a ha using res
  choose c hc using dv
  have ap (i) : 0 < a i :=
    Nat.pos_of_mul_pos_left (show 0 < m*a i by rw [← ha]; omega)
  have cp (i) : 0 < c i :=
    Nat.pos_of_mul_pos_left (show 0 < k i*c i by rw [← hc]; omega)
  have ac (i) : B.Coprime (a i) := by
    have g := Nat.Coprime.coprime_dvd_right (show k i ∣ D+1 from ⟨c i,hc i⟩) co
    have cm : B.Coprime (N+k i) := by
      obtain ⟨t,f⟩ := dn
      rw [f,Nat.coprime_mul_left_add_right]
      exact g
    rw [ha] at cm
    exact (Nat.coprime_mul_iff_right.mp cm).2
  let f (i : Fin K) := a i*c i
  have fc (i) : B.Coprime (f i) := (ac i).mul_right
    (Nat.Coprime.coprime_dvd_right (show c i ∣ D+1 from ⟨k i,by rw [hc i,mul_comm]⟩) co)
  have ee (i) : m*f i=N*c i+(D+1) := by
    unfold f
    rw [← mul_assoc,← ha,add_mul,← hc]
  have fi : Function.Injective f := by
    intro i j e
    have g := ee i
    rw [e,ee] at g
    have h := Nat.eq_of_mul_eq_mul_left n (Nat.add_right_cancel g)
    apply inj
    apply Nat.eq_of_mul_eq_mul_right (cp i)
    rw [← hc i,← h,← hc j]
  refine ⟨a,fun i => L*f i,fun i => N*f i,?_,?_,?_,?_,?_⟩
  · intro i j e
    have h := ha i
    rw [e,← ha j] at h
    exact inj (Nat.add_left_cancel h)
  · exact fun _ _ e => fi (Nat.eq_of_mul_eq_mul_left ll e)
  · exact fun _ _ e => fi (Nat.eq_of_mul_eq_mul_left n e)
  · intro i j
    refine ⟨separated b (ac i) dl,separated b (ac i) dn,?_⟩
    intro h
    change L*f i = N*f j at h
    rw [split,mul_assoc] at h
    exact separated b (fc i) dd (Nat.eq_of_mul_eq_mul_left ll h)
  · intro i
    have fp := Nat.mul_pos (ap i) (cp i)
    have lo : a i < L*f i :=
      (Nat.le_mul_of_pos_right (a i) (cp i)).trans_lt (by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right lbig fp)
    have hi : L*f i < N*f i := Nat.mul_lt_mul_of_pos_right
      (by rw [split]; simpa using Nat.mul_lt_mul_of_pos_left dbig ll) fp
    refine ⟨ap i,lo,hi,ac i,?_⟩
    calc
      _ = (m*a i)*(L*N*f i*f i) := by ring
      _ = N*(L*f i*(N*f i))+L*N*f i*(a i*(k i*c i)) := by
        rw [← ha]; unfold f; ring
      _ = _ := by rw [← hc i,split]; ring

/-- With d strictly between zero and n, only a residue test on divisors
of B^d+1 remains. -/
theorem power_pack {n d : ℕ} (b : 1 < B) (hd : 0 < d) (lt : d < n)
    (k : Fin K → ℕ) (inj : Function.Injective k)
    (dv : ∀ i, k i ∣ B^d+1) (res : ∀ i, m ∣ B^n+k i) : Pack B m (B^n) K := by
  apply pack_of_divisors (L := B^(n-d)) (D := B^d) b (pow_pos (by omega) _)
    _ (dvd_pow_self _ (by omega)) (dvd_pow_self _ hd.ne') k inj dv res
  rw [← pow_add,Nat.sub_add_cancel lt.le]

end ErdosStraus.Powers
