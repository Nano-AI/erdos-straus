module

public import ErdosStraus.FiniteVariance
public import ErdosStraus.ReciprocalAP
public import ErdosStraus.Avoidance

/-! Almost every positive integer has an index-one solution and many disjoint
pairs at larger indices. The pairs come from a common prime divisor. All
6K+3 denominators are distinct, including the early solution. -/
public section
namespace ErdosStraus
open Finset Filter
open scoped Topology

private theorem multiple_frequency {q : ℕ} (hq : 0 < q) :
    Tendsto (fun H : ℕ => proportion (Ioc 0 H) (fun n => q ∣ n))
      atTop (𝓝 (q : ℝ)⁻¹) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have low := (tendsto_const_nhds (x := (q : ℝ)⁻¹)).sub
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with H hH
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    simp only [Pi.inv_apply,proportion_def,Nat.Ioc_filter_dvd_card_eq_div,
      Nat.card_Ioc,Nat.sub_zero]
    have h : (H : ℝ) < q * (((H / q : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ H hq
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with H hH
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    rw [proportion_def,Nat.Ioc_filter_dvd_card_eq_div,Nat.card_Ioc,Nat.sub_zero]
    have h : (q : ℝ) * ((H / q : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.mul_div_le H q
    field_simp
    linarith

private theorem prime_divisor_batch {F : Finset ℕ} (primes : ∀ q ∈ F, Nat.Prime q) :
    Variance.Batch (fun H => Ioc 0 H) (fun q n => q ∣ n) (fun q => (q : ℝ)⁻¹) F := by
  constructor
  · exact fun q hq => multiple_frequency (primes q hq).pos
  · intro q hq r hr ne
    have cop := (Nat.coprime_primes (primes q hq) (primes r hr)).mpr ne
    have lim := multiple_frequency (Nat.mul_pos (primes q hq).pos (primes r hr).pos)
    rw [Nat.cast_mul,mul_inv] at lim
    apply lim.congr
    intro H
    apply proportion_congr
    intro n _
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

/-- Avoiding every prime factor in a reduced class above a fixed cutoff
is an event of natural density zero. -/
theorem missing_prime_factor_density {a M : ℕ} (pos : 0 < M) (co : a.Coprime M) (C : ℕ) :
    Tendsto (fun H : ℕ => proportion (Ioc 0 H)
      (fun n => ¬∃ p : ℕ, p.Prime ∧ p ≡ a [MOD M] ∧ C < p ∧ p ∣ n))
      atTop (𝓝 0) := by
  have grows : Tendsto (fun H : ℕ => (Ioc 0 H).card) atTop atTop := by
    simp only [Nat.card_Ioc,Nat.sub_zero]
    exact tendsto_id
  apply Variance.rare_of_batches grows (fun q n => q ∣ n) (fun q => (q : ℝ)⁻¹) 1
  intro R
  obtain ⟨F,good,big⟩ := large_reciprocal_block_ap pos co C R
  refine ⟨F,prime_divisor_batch (fun q hq => (good q hq).1),big,0,?_⟩
  intro n _ miss
  apply Nat.lt_one_iff.mpr
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨p,h⟩
  obtain ⟨hp,hd⟩ : p ∈ F ∧ p ∣ n := by simpa only [successful,mem_filter] using h
  obtain ⟨prime,rem,large⟩ := good p hp
  exact miss ⟨p,prime,rem,large,hd⟩

/-- A divisor r > 2 that is 2 modulo 3 gives three distinct denominators
at index one. The cutoff removes the repeated pair at r = 2. -/
theorem strict_first_multiple {n r : ℕ} (hn : 0 < n) (gt : 2 < r)
    (rem : r % 3 = 2) (dv : r ∣ n) :
    ∃ x u : ℕ, 0 < x ∧ x < n ∧ n < n*u ∧
      4 / (n : ℚ) = 1 / (x : ℚ) + 1 / (n : ℚ) + 1 / ((n*u : ℕ) : ℚ) := by
  obtain ⟨l,rfl⟩ := dv
  let b := (r+1)/3
  have hl := Nat.pos_of_mul_pos_left hn
  have hb : 1 < b := by unfold b; omega
  have bal : 4*b = r+b+1 := by unfold b; omega
  refine ⟨b*l,b,by positivity,Nat.mul_lt_mul_of_pos_right (by omega) hl,
    by simpa using Nat.mul_lt_mul_of_pos_left hb hn,?_⟩
  apply (fractions_iff hn (by positivity) hn (by positivity)).mpr
  calc
    _ = (4*b)*(l^3*r^2*b) := by ring
    _ = _ := by rw [bal]; ring

/-- One strict index-one solution, and K linked pairs from one prime divisor.
The count includes the early triple as well as every scaled denominator. -/
@[expose] def IntegerPairs (n B K : ℕ) : Prop :=
  ∃ x u : ℕ, 0 < x ∧ x < n ∧ n < n*u ∧
    4 / (n : ℚ) = 1 / (x : ℚ) + 1 / (n : ℚ) + 1 / ((n*u : ℕ) : ℚ) ∧
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p*k ∧ ∃ S : Fin K → Finset ℕ,
      (∀ i, FractionPair p B (S i) ∧ ScaledFractionPair n B k ((S i).image (· * k))) ∧
      ((univ.biUnion (fun i => (S i).image (· * k))) ∪ {x,n,n*u}).card = 6*K+3

theorem integer_pairs_of_factors {n B K r p : ℕ} (hn : 0 < n) (gt : 2 < r)
    (rem : r % 3 = 2) (dv : r ∣ n) (prime : p.Prime) (hd : p ∣ n)
    (good : PairedProperty p B (K+3)) : IntegerPairs n B K := by
  obtain ⟨x,u,hx,lt,upper,eq⟩ := strict_first_multiple hn gt rem dv
  obtain ⟨k,rfl⟩ := hd
  have hk := Nat.pos_of_mul_pos_left hn
  obtain ⟨_,_,S,rows,count⟩ := good
  let T : Finset ℕ := {x,p*k,p*k*u}
  have three : T.card = 3 := by
    unfold T
    repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
    rfl
  let R (i : Fin (K+3)) := (S i).image (· * k)
  have scaled (i) : ScaledFractionPair (p*k) B k (R i) :=
    scale_fraction_pair prime.pos hk (rows i)
  have total : (univ.biUnion R).card = 6*(K+3) := by
    unfold R
    rw [← biUnion_image,card_image_of_injective _ (fun _ _ => Nat.eq_of_mul_eq_mul_right hk),count]
  obtain ⟨f,size,dis⟩ := avoid_denominators (K := K) (L := 3) scaled total T three.le
  refine ⟨x,u,hx,lt,upper,eq,p,k,prime,hk,rfl,S ∘ f,fun i => ⟨rows _,scaled _⟩,?_⟩
  change ((univ.biUnion (R ∘ f)) ∪ T).card = _
  rw [card_union_of_disjoint dis,size,three]

/-- For every fixed B and K, the joint property has natural density one. -/
theorem integer_pairs_density (B K : ℕ) :
    Tendsto (fun H : ℕ => proportion (Ioc 0 H) (fun n => IntegerPairs n B K))
      atTop (𝓝 1) := by
  classical
  obtain ⟨a,M,C,pos,co,good⟩ := paired_fractions_in_progression B (K+3)
  have early := missing_prime_factor_density (by decide : 0 < 3) (by decide : Nat.Coprime 2 3) 2
  have many := missing_prime_factor_density pos co C
  have bound := early.add many
  rw [add_zero] at bound
  let P (n : ℕ) := IntegerPairs n B K
  have rare : Tendsto (fun H : ℕ => proportion (Ioc 0 H) (fun n => ¬P n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
      (fun _ => proportion_nonneg _ _) ?_
    intro H
    apply proportion_cover
    intro n hn fail
    have np := (mem_Ioc.mp hn).1
    by_contra! both
    obtain ⟨⟨r,_,rem,gt,dv⟩,⟨p,prime,eq,large,hd⟩⟩ := both
    exact fail (integer_pairs_of_factors np gt rem dv prime hd (good p prime large eq).2)
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub rare
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with H hH
  have hp : (0 : ℝ) < (Ioc 0 H).card := by
    rw [Nat.card_Ioc,Nat.sub_zero]; exact_mod_cast hH
  change 1 - proportion _ (fun n => ¬P n) = proportion _ P
  rw [sub_eq_iff_eq_add,proportion_def,proportion_def,← add_div,← Nat.cast_add,
    card_filter_add_card_filter_not,div_self hp.ne']

end ErdosStraus
