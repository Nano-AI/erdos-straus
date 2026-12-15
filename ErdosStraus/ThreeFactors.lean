module

public import ErdosStraus.ShiftThirtyOne
import Mathlib.Algebra.GCDMonoid.Nat

/-! For every even first denominator at shift 31, a successful pair of divisors
can be supported on the fixed factor 2 and at most three further prime factors.
The remaining failures outside the two fifth-power classes have seven profiles. -/
public section
namespace ErdosStraus

/-- The two tests at shift 31 on divisors of 2n. Here n can be just a
subproduct of m. The first denominator in the equation remains 2m. -/
@[expose] def Hit31 (n : ℕ) : Prop :=
  ∃ u v : ℕ, u ∣ 2*n ∧ v ∣ 2*n ∧ (31 ∣ u+v ∨ 31 ∣ 1+4*u*v)

/-- A certificate involving at most three prime factors, counted with multiplicity. -/
@[expose] def Short31 (m : ℕ) : Prop :=
  ∃ r s t : ℕ, (r = 1 ∨ r.Prime) ∧ (s = 1 ∨ s.Prime) ∧ (t = 1 ∨ t.Prime) ∧
    r*s*t ∣ m ∧ Hit31 (r*s*t)

namespace Profile31

/-- Maximal additional lists of prime residues after deleting all 1s. -/
@[expose] def profiles : List (List (ZMod 31)) :=
  [[11,21,18], [22,22,10], [26,26,20], [7,6,6], [19,17,17], [28,12,24], [22,22,17,17]]

/-- Submultiset test by removing one occurrence at a time. -/
@[expose] def fits : List (ZMod 31) → List (ZMod 31) → Bool
  | [], _ => true
  | r::rs, l => decide (r ∈ l) && fits rs (l.erase r)

@[expose] def flat (n : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ n → (r : ZMod 31) = 1

@[expose] def extra (m : ℕ) : Prop :=
  ∃ (l : List ℕ) (n : ℕ), m = l.prod * n ∧ (∀ r ∈ l, Nat.Prime r) ∧ flat n ∧
    profiles.any (fits (l.map fun d : ℕ => (d : ZMod 31))) = true

/-- All subproducts, including 1. -/
private def box : List (ZMod 31) → List (ZMod 31)
  | [] => [1]
  | r::rs => box rs ++ (box rs).map (r * ·)

private abbrev safe (u v : ZMod 31) : Prop := u+v ≠ 0 ∧ 1+4*u*v ≠ 0

private def quiet (l : List (ZMod 31)) : Bool :=
  let d := box (2::l)
  d.all fun u => d.all fun v => decide (safe u v)

private abbrev seed (a b : ZMod 31) : Prop :=
  (¬ InQ31 (a^5) ∧ ¬ InE31 (b^5)) ∨ (a^5 = b^5 ∧ a^5 ≠ 1 ∧ InE31 (a^5))

-- The first two positions escape both fifth-power classes. If every
-- sublist of length at most three is quiet, the list fits a profile
-- through length four. In that last case the two extra residues agree,
-- and a third copy of that residue would win.
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
private theorem table :
    ∀ a b : ZMod 31, seed a b → quiet [a,b] = true →
      profiles.any (fits [a,b]) = true ∧
      ∀ c : ZMod 31, c ≠ 1 → quiet [a,b,c] = true →
        profiles.any (fits [a,b,c]) = true ∧
        ∀ d : ZMod 31, d ≠ 1 → quiet [a,b,d] = true →
          quiet [a,c,d] = true → quiet [b,c,d] = true →
          profiles.any (fits [a,b,c,d]) = true ∧ quiet [c,d,d] = false ∧ c = d := by
  unfold seed InQ31 InE31
  decide +kernel

private theorem profiles_miss : profiles.all quiet = true := by decide +kernel


private theorem box_cons {a b : ZMod 31} {l : List (ZMod 31)} :
    b ∈ box (a::l) ↔ b ∈ box l ∨ ∃ c ∈ box l, a*c = b := by
  rw [box,List.mem_append,List.mem_map]

private theorem inside {l : List (ZMod 31)} {a b : ZMod 31} (ha : a ∈ l)
    (hb : b ∈ box (l.erase a)) : b ∈ box l ∧ a*b ∈ box l := by
  induction l generalizing b with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases eq : x = a
    · subst x
      rw [List.erase_cons_head] at hb
      exact ⟨box_cons.mpr (.inl hb),box_cons.mpr (.inr ⟨_,hb,rfl⟩)⟩
    have tail := List.mem_of_ne_of_mem (Ne.symm eq) ha
    rw [List.erase_cons_tail (by simpa using eq)] at hb
    rcases box_cons.mp hb with hb|⟨c,hc,rfl⟩
    · have h := ih tail hb
      exact ⟨box_cons.mpr (.inl h.1),box_cons.mpr (.inl h.2)⟩
    have h := ih tail hc
    exact ⟨box_cons.mpr (.inr ⟨_,h.1,rfl⟩),box_cons.mpr (.inr ⟨_,h.2,mul_left_comm _ _ _⟩)⟩

private theorem box_subset {l k : List (ZMod 31)} (f : fits l k = true) :
    ∀ b ∈ box l, b ∈ box k := by
  induction l generalizing k with
  | nil =>
    intro b hb
    simp [box] at hb
    subst b
    clear f
    induction k with
    | nil => simp [box]
    | cons r k ih => exact box_cons.mpr (.inl ih)
  | cons r l ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at f
    intro b hb
    rcases box_cons.mp hb with hb|⟨c,hc,rfl⟩
    · exact (inside f.1 (ih f.2 _ hb)).1
    · exact (inside f.1 (ih f.2 _ hc)).2

private theorem subproducts (l : List ℕ) (atoms : ∀ r ∈ l, r = 1 ∨ Nat.Prime r) (b : ZMod 31) :
    b ∈ box (l.map fun d : ℕ => (d : ZMod 31)) ↔ ∃ u : ℕ, u ∣ l.prod ∧ (u : ZMod 31) = b := by
  induction l generalizing b with
  | nil => simp [box,eq_comm]
  | cons r l ih =>
    specialize ih (fun t ht => atoms t (List.mem_cons_of_mem _ ht))
    rw [List.map_cons,box_cons,List.prod_cons]
    constructor
    · rintro (h|⟨w,hw,rfl⟩)
      · obtain ⟨u,hu,rfl⟩ := (ih _).mp h
        exact ⟨_,Nat.dvd_mul_left_of_dvd hu r,rfl⟩
      · obtain ⟨u,hu,rfl⟩ := (ih _).mp hw
        exact ⟨_,Nat.mul_dvd_mul_left r hu,Nat.cast_mul _ _⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨t,v,dt,dv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hu
      have e : t = 1 ∨ t = r := by
        rcases atoms r (by simp) with e|hr
        · exact .inl (Nat.eq_one_of_dvd_one (by rwa [e] at dt))
        · exact (Nat.dvd_prime hr).mp dt
      have hv := (ih _).mpr ⟨v,dv,rfl⟩
      rcases e with rfl|rfl
      · exact .inl (by rwa [one_mul])
      · exact .inr ⟨_,hv,(Nat.cast_mul _ _).symm⟩

private theorem quiet_iff (l : List ℕ) (atoms : ∀ r ∈ l, r = 1 ∨ Nat.Prime r) :
    quiet (l.map fun d : ℕ => (d : ZMod 31)) = true ↔ ¬Hit31 l.prod := by
  have sub := subproducts (2::l) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inr Nat.prime_two
    · exact atoms _ hr)
  simp only [List.map_cons,Nat.cast_two,List.prod_cons] at sub
  simp only [quiet,List.all_eq_true,decide_eq_true_eq,sub]
  constructor
  · rintro h ⟨u,v,du,dv,w⟩
    have no := h _ ⟨u,du,rfl⟩ _ ⟨v,dv,rfl⟩
    simp only [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at w
    exact w.elim no.1 no.2
  · rintro h _ ⟨u,du,rfl⟩ _ ⟨v,dv,rfl⟩
    have no : ¬(31 ∣ u+v ∨ 31 ∣ 1+4*u*v) := fun w => h ⟨_,_,du,dv,w⟩
    simpa only [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      not_or, safe, ne_eq] using no

private theorem flat_div {n : ℕ} (hn : 0 < n) (f : flat n) (u : ℕ) (du : u ∣ n) :
    (u : ZMod 31) = 1 := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases one : u = 1
    · simp [one]
    obtain ⟨r,hr,t,rfl⟩ := Nat.exists_prime_and_dvd one
    have dt := dvd_trans (dvd_mul_left _ _) du
    have lt : t < r*t := by
      simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (Nat.pos_of_dvd_of_pos dt hn)
    rw [Nat.cast_mul,f r hr (dvd_trans (dvd_mul_right _ _) du),ih _ lt dt,one_mul]

private theorem extra_miss {m : ℕ} (pos : 0 < m) (e : extra m) : ¬Hit31 m := by
  obtain ⟨l,n,rfl,primes,f,fit⟩ := e
  obtain ⟨k,hk,hf⟩ := List.any_eq_true.mp fit
  have inc := box_subset (show fits (2 :: l.map fun d : ℕ => (d : ZMod 31)) (2::k) = true by
    simpa only [fits,List.mem_cons,or_true,true_or,decide_true,Bool.true_and,List.erase_cons_head]
      using hf)
  have yes := List.all_eq_true.mp profiles_miss k hk
  simp only [quiet,List.all_eq_true,decide_eq_true_eq] at yes
  have mem (u : ℕ) (du : u ∣ 2*(l.prod*n)) : (u : ZMod 31) ∈ box (2::k) := by
    rw [← mul_assoc] at du
    obtain ⟨a,b,da,db,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul du
    rw [Nat.cast_mul,flat_div (Nat.pos_of_mul_pos_left pos) f _ db,mul_one]
    apply inc
    have sub := subproducts (2::l) (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact .inr Nat.prime_two
      · exact .inr (primes _ hr)) a
    simp only [List.map_cons,Nat.cast_two,List.prod_cons] at sub
    exact sub.mpr ⟨_,da,rfl⟩
  rintro ⟨u,v,du,dv,w⟩
  have no := yes _ (mem u du) _ (mem v dv)
  simp only [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at w
  exact w.elim no.1 no.2

private theorem classes {z : ZMod 31} : (CubeClass z ↔ InQ31 z) ∧ (NarrowClass z ↔ InE31 z) := by
  revert z
  unfold CubeClass NarrowClass InQ31 InE31
  decide +kernel

private theorem old_miss {m : ℕ} (pos : 0 < m)
    (old : CubePrimes 31 5 m ∨ NarrowPrimes 31 5 m) : ¬Hit31 m := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have no := (index_six_factor_iff (by decide : 2 < 31) pos).mpr old
  rintro ⟨u,v,du,dv,w⟩
  have strip {d : ℕ} (dd : d ∣ 2*m) :
      ∃ t, t ∣ m ∧ (d : ZMod 31)^5 = (t : ZMod 31)^5 := by
    obtain ⟨a,t,da,dt,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dd
    refine ⟨_,dt,?_⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp da with rfl|rfl
    · rw [one_mul]
    · rw [Nat.cast_mul,Nat.cast_two,mul_pow,show (2 : ZMod 31)^5 = 1 by decide,one_mul]
  obtain ⟨r,dr,er⟩ := strip du
  obtain ⟨s,ds,es⟩ := strip dv
  have out : ∀ a b : ZMod 31, (a+b = 0 ∨ 1+4*a*b = 0) →
      (¬InQ31 (a^5) ∨ ¬InQ31 (b^5)) ∧ (¬InE31 (a^5) ∨ ¬InE31 (b^5)) := by
    unfold InQ31 InE31
    decide +kernel
  simp only [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at w
  have z := out _ _ w
  rw [er,es] at z
  simp only [classes.1,classes.2] at no
  exact no ⟨z.1.elim (fun h => ⟨r,dr,h⟩) (fun h => ⟨s,ds,h⟩),
    z.2.elim (fun h => ⟨r,dr,h⟩) (fun h => ⟨s,ds,h⟩)⟩

/-- Outside the two fifth-power classes, one or two prime factors
already explain why both classes are escaped. -/
private theorem find_seed {m : ℕ} (miss : ¬ Short31 m)
    (nc : ¬ CubePrimes 31 5 m) (ne : ¬ NarrowPrimes 31 5 m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r*s ∣ m ∧ seed r s := by
  unfold CubePrimes at nc
  push Not at nc
  obtain ⟨r,hr,dr,bad⟩ := nc
  have nq := mt classes.1.mpr bad
  have one := (quiet_iff [r] (by simp [hr])).mpr (by
    simpa using (show ¬ Hit31 (r*1*1) from
      fun h => miss ⟨_,_,_,.inr hr,.inl rfl,.inl rfl,by simpa using dr,h⟩))
  have check : ∀ z : ZMod 31, quiet [z] = true → ¬InQ31 (z^5) → InE31 (z^5) := by
    unfold InQ31 InE31
    decide +kernel
  have good := check r one nq
  by_cases e : ∀ s : ℕ, s.Prime → s ∣ m → NarrowClass ((s : ZMod 31)^5)
  · have rep : ¬(∀ a b : ℕ, a.Prime → b.Prime → a*b ∣ m →
        (a : ZMod 31)^5 = (b : ZMod 31)^5 → (a : ZMod 31)^5 = 1) := fun h => ne ⟨e,h⟩
    push Not at rep
    obtain ⟨u,v,hu,hv,dv,eq,n1⟩ := rep
    exact ⟨u,v,hu,hv,dv,.inr ⟨eq,n1,classes.2.mp (e u hu (dvd_trans (dvd_mul_right _ _) dv))⟩⟩
  push Not at e
  obtain ⟨s,hs,ds,ns⟩ := e
  have out := mt classes.2.mpr ns
  have cop := hr.coprime_iff_not_dvd.mpr (fun h => by
    rcases (Nat.dvd_prime hs).mp h with h1|eq
    · exact hr.ne_one h1
    · exact out (eq ▸ good))
  exact ⟨r,s,hr,hs,cop.mul_dvd_of_dvd_of_dvd dr ds,.inl ⟨nq,out⟩⟩

private theorem peel {n : ℕ} (f : ¬flat n) :
    ∃ t b : ℕ, t.Prime ∧ (t : ZMod 31) ≠ 1 ∧ n = t*b := by
  unfold flat at f
  push Not at f
  obtain ⟨t,ht,⟨b,eq⟩,ne⟩ := f
  exact ⟨t,b,ht,ne,eq⟩

private theorem classify {m : ℕ} (miss : ¬Short31 m) :
    CubePrimes 31 5 m ∨ NarrowPrimes 31 5 m ∨ extra m := by
  by_cases nc : CubePrimes 31 5 m
  · exact .inl nc
  right
  by_cases ne : NarrowPrimes 31 5 m
  · exact .inl ne
  right
  obtain ⟨r,s,hr,hs,⟨b,rfl⟩,seeded⟩ := find_seed miss nc ne
  have pair : quiet [r,s] = true :=
    (quiet_iff [r,s] (by simp [hr,hs])).mpr (by
      simpa using (show ¬ Hit31 (r*s*1) from fun h =>
        miss ⟨_,_,_,.inr hr,.inr hs,.inl rfl,by simp,h⟩))
  have init := table _ _ seeded pair
  by_cases f : flat b
  · exact ⟨[r,s],b,by simp,by simp [hr,hs],f,init.1⟩
  obtain ⟨t,b',ht,nt,rfl⟩ := peel f
  have triple {i j k : ℕ} (hi : i.Prime) (hj : j.Prime) (hk : k.Prime)
      (dvd : i*j*k ∣ r*s*(t*b')) : quiet [i,j,k] = true :=
    (quiet_iff [i,j,k] (by simp [hi,hj,hk])).mpr (by
      simpa [mul_assoc] using (show ¬ Hit31 (i*j*k) from fun h =>
        miss ⟨_,_,_,.inr hi,.inr hj,.inr hk,dvd,h⟩))
  have third := init.2 _ nt (triple hr hs ht ⟨b',by ring⟩)
  by_cases g : flat b'
  · exact ⟨[r,s,t],b',by simp [mul_assoc],by simp [hr,hs,ht],g,third.1⟩
  obtain ⟨u,b'',hu,nu,rfl⟩ := peel g
  have last {k c : ℕ} (hk : k.Prime) (nk : (k : ZMod 31) ≠ 1) (eq : u*b'' = k*c) :=
    third.2 _ nk (triple hr hs hk ⟨t*c,by rw [eq]; ring⟩)
      (triple hr ht hk ⟨s*c,by rw [eq]; ring⟩) (triple hs ht hk ⟨r*c,by rw [eq]; ring⟩)
  have fourth := last hu nu (c := b'') rfl
  refine ⟨[r,s,t,u],b'',by simp [mul_assoc],by simp [hr,hs,ht,hu],?_,fourth.1⟩
  by_contra n
  obtain ⟨v,c,hv,nv,eq⟩ := peel n
  have fifth := last hv nv (c := u*c) (by rw [eq]; ring)
  have conflict := triple ht hu hv ⟨r*s*c,by rw [eq]; ring⟩
  rw [fifth.2.2.symm.trans fourth.2.2] at conflict
  rw [fourth.2.1] at conflict
  contradiction

end Profile31

open Profile31

theorem short31_hit {m : ℕ} (h : Short31 m) : Hit31 m := by
  obtain ⟨r,s,t,_,_,_,dvd,u,v,du,dv,w⟩ := h
  exact ⟨u,v,dvd_trans du (Nat.mul_dvd_mul_left 2 dvd),
    dvd_trans dv (Nat.mul_dvd_mul_left 2 dvd),w⟩

/-- A complete prime-factor classification at shift 31 when x is even. -/
theorem no_even_shift_thirty_one_iff {p m : ℕ} (hp : p.Prime) (lt : 31 < p) (eq : 8*m=p+31) :
    ¬Slice p (2*m) ↔ CubePrimes 31 5 m ∨ NarrowPrimes 31 5 m ∨ Profile31.extra m := by
  have pos : 0 < m := by omega
  have test : Slice p (2*m) ↔ Hit31 m := slice_iff_two_tests hp (by decide) lt (by omega)
  rw [test]
  constructor
  · exact fun miss => classify (mt short31_hit miss)
  · rintro (c|n|e)
    · exact old_miss pos (.inl c)
    · exact old_miss pos (.inr n)
    · exact extra_miss pos e

/-- To find a pair at 2m, testing subproducts of m of length at most three
is complete. In particular this covers all six Mordell classes at shift 31. -/
theorem even_shift_thirty_one_iff {p m : ℕ} (hp : p.Prime) (lt : 31 < p) (eq : 8*m=p+31) :
    Slice p (2*m) ↔ Short31 m := by
  constructor
  · intro h
    by_contra miss
    exact (no_even_shift_thirty_one_iff hp lt eq).mpr (classify miss) h
  · exact fun h => (slice_iff_two_tests hp (by decide) lt (by omega)).mpr (short31_hit h)

end ErdosStraus
