module

public import ErdosStraus.PowerGrid
public import ErdosStraus.PowerSeed
import Mathlib.Data.Nat.Log

/-!
Every fixed numerator and every integer base greater than one, including
even bases, squares and common factors. The construction is uniform above
a threshold depending only on the numerator and the base.
-/
public section
namespace ErdosStraus.Powers
variable {B b m A C h t K P : ℕ}

/-- Remove successive squares from the base, retaining the exponent. -/
theorem nonsquare_base (b : 1 < B) :
    ∃ a h : ℕ, 1 < a ∧ ¬ IsSquare a ∧ 0 < h ∧ B = a^h := by
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases sq : IsSquare B
    · obtain ⟨d,rfl⟩ := sq
      have hd : 1 < d := by
        by_contra! small
        have := Nat.mul_le_mul small small
        omega
      have lt : d < d*d := by simpa using Nat.mul_lt_mul_of_pos_left hd (by omega : 0 < d)
      obtain ⟨a,h,ha,ns,hh,e⟩ := ih d lt hd
      exact ⟨a,h*2,ha,ns,by omega,by rw [pow_mul,pow_two,e]⟩
    exact ⟨B,1,b,sq,by decide,by rw [pow_one]⟩

/-- Split off the part of m supported on prime divisors of b. -/
theorem reduce_numerator (b m : ℕ) (hm : 0 < m) :
    ∃ C A t : ℕ, 0 < C ∧ 0 < A ∧ m = C*A ∧ C ∣ b^t ∧ b.Coprime A := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases co : b.Coprime m
    · exact ⟨1,m,0,by decide,hm,(one_mul _).symm,one_dvd _,co⟩
    obtain ⟨q,hq,d,u,rfl⟩ := Nat.Prime.not_coprime_iff_dvd.mp co
    have hu := Nat.pos_of_mul_pos_left hm
    have lt : u < q*u := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hu
    obtain ⟨c,a,t,hc,ha,eq,dv,ca⟩ := ih u lt hu
    refine ⟨q*c,a,t+1,Nat.mul_pos hq.pos hc,ha,by rw [eq,mul_assoc],?_,ca⟩
    rw [pow_succ']
    exact Nat.mul_dvd_mul d dv

theorem Pack.cancelled (pack : Pack b A P K) (C h : ℕ) : Pack (b^h) (C*A) (C*P) K := by
  obtain ⟨x,y,z,hx,hy,hz,cross,data⟩ := pack
  refine ⟨x,y,z,hx,hy,hz,cross,?_⟩
  intro i
  obtain ⟨pos,xy,yz,co,eq⟩ := data i
  refine ⟨pos,xy,yz,co.pow_left h,?_⟩
  calc
    _ = C*(A*x i*y i*z i) := by ring
    _ = _ := by rw [eq,mul_assoc]

/-- One bound works for every positive reduced numerator up to m.
This lets the cofactor of the denominator vary without any restriction. -/
theorem seeds_up_to (hb : 1 < b) (ns : ¬ IsSquare b) (m : ℕ) :
    ∃ U : ℕ, 0 < U ∧ ∀ A P : ℕ, 0 < A → A ≤ m → b.Coprime A → P.Coprime A →
      ∃ s r : ℕ, 0 < s ∧ s ≤ U ∧ r ∣ b^s+1 ∧ A ∣ P+r := by
  induction m with
  | zero => exact ⟨1,by decide,fun _ _ pos le => (by omega)⟩
  | succ m ih =>
    obtain ⟨T,ht,prev⟩ := ih
    by_cases co : b.Coprime (m+1)
    · obtain ⟨V,hv,last⟩ := bounded_seed hb ns (Nat.succ_pos m) co
      refine ⟨max T V,by omega,?_⟩
      intro A P pos le ca cp
      by_cases eq : A = m+1
      · subst A
        obtain ⟨s,r,hs,lo,_,d,e⟩ := last P cp
        exact ⟨s,r,hs,by omega,d,e⟩
      obtain ⟨s,r,hs,lo,d,e⟩ := prev A P pos (by omega) ca cp
      exact ⟨s,r,hs,by omega,d,e⟩
    · refine ⟨T,ht,?_⟩
      intro A P pos le ca cp
      have ne : A ≠ m+1 := by rintro rfl; contradiction
      exact prev A P pos (by omega) ca cp

/-- The same supply of triples works for every positive multiple of
B^n. In each of them the first denominator is coprime to B, even if
the cofactor contains further primes dividing B. -/
theorem index_threshold_multiples (hb : 1 < B) (hm : 0 < m) :
    ∃ T : ℕ, 0 < T ∧ ∀ n M : ℕ, Odd M → T*M ≤ n →
      ∀ S : Finset ℕ, (∀ e ∈ S, Index e ∧ e ∣ M) →
        ∀ N : ℕ, 0 < N → B^n ∣ N → Pack B m N (2^(S.card+1-m)) := by
  obtain ⟨b,h,bb,ns,hh,base⟩ := nonsquare_base hb
  obtain ⟨C,A,t,hc,ha,cm,dc,co⟩ := reduce_numerator b m hm
  obtain ⟨U,hu,seed⟩ := seeds_up_to bb ns A
  refine ⟨t+1+U,by omega,?_⟩
  intro n M ho hn S idx N hn' db
  have mp : 0 < M := by rcases ho with ⟨l,f⟩; omega
  have room : t+(U*M+1) ≤ h*n := by
    have := Nat.le_mul_of_pos_left n hh
    have := Nat.le_mul_of_pos_right (t+1) mp
    rw [add_mul (t+1)] at hn
    omega
  rw [base,← pow_mul] at db
  have dv : C*b^(U*M+1) ∣ N := by
    apply dvd_trans _ db
    exact dvd_trans (Nat.mul_dvd_mul dc (dvd_refl (b^(U*M+1)))) (by rw [← pow_add]; exact pow_dvd_pow _ room)
  obtain ⟨l,hl⟩ := dv
  let R := b^(U*M+1)*l
  have eq : N = C*R := by rw [hl,mul_assoc]
  let g := Nat.gcd A R
  let a := A/g
  let P := R/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left R ha
  have ea : g*a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ep : g*P = R := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp : 0 < P := Nat.pos_of_mul_pos_left (show 0 < g*P by
    rw [ep]; exact Nat.pos_of_mul_pos_left (by rwa [← eq] : 0 < C*R))
  have pa : 0 < a := Nat.pos_of_mul_pos_left (by rwa [ea] : 0 < g*a)
  have la : a ≤ A := ea ▸ Nat.le_mul_of_pos_left a hg
  have ca : b.Coprime a := co.coprime_dvd_right (by rw [← ea]; exact dvd_mul_left _ _)
  have cg : b.Coprime g := co.coprime_dvd_right (Nat.gcd_dvd_left _ _)
  have cp : P.Coprime a := (Nat.coprime_div_gcd_div_gcd hg).symm
  obtain ⟨s,r,hs,le,d,rem⟩ := seed a P pa la ca cp
  have ds : b^(s*M+1) ∣ P := by
    apply (cg.pow_left _).dvd_of_dvd_mul_left
    rw [ep]
    exact dvd_trans (pow_dvd_pow _ (Nat.add_le_add_right (Nat.mul_le_mul_right M le) 1))
      (dvd_mul_right _ _)
  have pack := (pack_of_indices bb pa hp hs ho d rem ds idx).cancelled (C*g) h
  have small : a ≤ m := la.trans (by rw [cm]; exact Nat.le_mul_of_pos_left A hc)
  rw [mul_assoc C g a,mul_assoc C g P,ea,ep,← cm,← eq,← base] at pack
  exact pack.restrict (Nat.pow_le_pow_right (by decide) (by omega))

/-- For each fixed base B and numerator m, one constant works for every
odd M and every collection of eligible indices dividing M. -/
theorem index_threshold (hb : 1 < B) (hm : 0 < m) :
    ∃ T : ℕ, 0 < T ∧ ∀ n M : ℕ, Odd M → T*M ≤ n →
      ∀ S : Finset ℕ, (∀ e ∈ S, Index e ∧ e ∣ M) →
        Pack B m (B^n) (2^(S.card+1-m)) := by
  obtain ⟨T,ht,all⟩ := index_threshold_multiples hb hm
  exact ⟨T,ht,fun n M ho hn S idx => all n M ho hn S idx _ (by positivity) (dvd_refl _)⟩

/-- Taking M=15^j produces an explicit two-parameter bound. All 3K
entries in the family are pairwise distinct, and no triple is a scaling
of a representation from a lower power of the base. -/
theorem grid_threshold (hb : 1 < B) (hm : 0 < m) :
    ∃ T : ℕ, 0 < T ∧ ∀ n j : ℕ, T*15^j ≤ n →
      Pack B m (B^n) (2^(j^2+1-m)) := by
  obtain ⟨T,ht,all⟩ := index_threshold hb hm
  refine ⟨T,ht,?_⟩
  intro n j hn
  obtain ⟨S,e,idx⟩ := grid j
  rw [← e]
  exact all n (15^j) ((by decide : Odd 15).pow) hn S idx

/-- A direct existence statement at the original numerator. -/
theorem high_powers (hb : 1 < B) :
    ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Solvable (B^n) := by
  obtain ⟨T,_,all⟩ := grid_threshold hb (by decide : 0 < 4)
  exact ⟨T,fun n hn => (all n 0 (by simpa)).solvable (by positivity)⟩


/-- For every fixed numerator m, fixed base B greater than one, and
fixed degree k, all sufficiently large exponents n have at least n^k
triples with pairwise distinct entries, each starting coprime to B. -/
theorem superpolynomial (hb : 1 < B) (hm : 0 < m) (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Pack B m (B^n) (n^k) := by
  obtain ⟨T,ht,grid⟩ := grid_threshold hb hm
  refine ⟨2^(8*(T+16*k+m)),?_⟩
  intro n hn
  let j := Nat.log 2 n / 8
  have htwo : 1 < (2 : ℕ) := by decide
  have lg := Nat.le_log_of_pow_le htwo hn
  have jbig : T+16*k+m ≤ j := by unfold j; omega
  have np : n ≠ 0 := by
    have := lt_of_lt_of_le (by positivity : 0 < 2^(8*(T+16*k+m))) hn
    omega
  have room : T*15^j ≤ n := by
    calc
      _ ≤ 2^(4*j)*(2^4)^j := Nat.mul_le_mul (T.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(8*j) := by rw [← pow_mul,← pow_add,show 4*j+4*j=8*j by omega]
      _ ≤ 2^Nat.log 2 n := Nat.pow_le_pow_right (by decide) (by unfold j; omega)
      _ ≤ n := Nat.pow_log_le_self _ np
  have up : n ≤ 2^(16*j) := (Nat.lt_pow_succ_log_self htwo n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold j at *; omega))
  apply (grid n j room).restrict
  calc
    _ ≤ (2^(16*j))^k := Nat.pow_le_pow_left up _
    _ = 2^(16*j*k) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h := Nat.mul_le_mul_right j (show 16*k+m ≤ j by omega)
      have := Nat.le_mul_of_pos_right m (by omega : 0 < j)
      rw [add_mul,show 16*k*j=16*j*k by ring,← pow_two] at h
      omega

end ErdosStraus.Powers
