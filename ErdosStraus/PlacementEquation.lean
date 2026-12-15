module

public import ErdosStraus.PlacementBoth
public import ErdosStraus.CoordinateSplit

/-!
Exact normalization and reconstruction for a prime. Choosing the two
placements independently is equivalent to existence. Requiring a hit
in both with the same b,c is an explicitly weaker coverage criterion.
-/
public section
namespace ErdosStraus.Placement
open Coordinate
variable {p x y z a b c g h : ℕ}

/-- Type II, with the ordinary denominator first. -/
theorem two_of_rep (hp : p.Prime) (r : Represents p x (p*y) (p*z)) :
    ∃ g a b c, 0 < g ∧ Shape a b c ∧ x = g*b*c ∧ y = g*a*c ∧ z = g*a*b ∧
      4*g*a*b*c = p*a+1*(b+c) := by
  have nx := r.not_three
  obtain ⟨hx,hy,hz,e⟩ := r
  refine extract hx (Nat.pos_of_mul_pos_left hy) (Nat.pos_of_mul_pos_left hz)
    (hp.coprime_iff_not_dvd.mpr nx).symm (Nat.coprime_one_right _) (Nat.coprime_one_right _) ?_
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
  calc
    _ = 4*x*(p*y)*(p*z) := by ring
    _ = _ := by rw [e]; ring

/-- Type I, with the unique multiple first. -/
theorem one_of_rep (hp : p.Prime) (r : Represents p (p*x) y z)
    (ny : ¬p ∣ y) (nz : ¬p ∣ z) :
    ∃ g a b c, 0 < g ∧ Shape a b c ∧ x = g*b*c ∧ y = g*a*c ∧ z = g*a*b ∧
      4*g*a*b*c = 1*a+p*(b+c) := by
  obtain ⟨hx,hy,hz,e⟩ := r
  refine extract (Nat.pos_of_mul_pos_left hx) hy hz (Nat.coprime_one_right _)
    (hp.coprime_iff_not_dvd.mpr ny).symm (hp.coprime_iff_not_dvd.mpr nz).symm ?_
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  calc
    _ = 4*(p*x)*y*z := by ring
    _ = _ := by rw [e]; ring

theorem two_rep (hp : 0 < p) (s : Shape a b c) (hg : 0 < g)
    (e : 4*g*a*b*c = p*a+1*(b+c)) :
    Represents p (g*b*c) (p*(g*a*c)) (p*(g*a*b)) := by
  obtain ⟨ha,hb,hc,_,_⟩ := s
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  calc
    _ = p^2*(4*(g*b*c)*(g*a*c)*(g*a*b)) := by ring
    _ = _ := by rw [assemble e]; ring

theorem one_rep (hp : 0 < p) (s : Shape a b c) (hg : 0 < g)
    (e : 4*g*a*b*c = 1*a+p*(b+c)) :
    Represents p (p*(g*b*c)) (g*a*c) (g*a*b) := by
  obtain ⟨ha,hb,hc,_,_⟩ := s
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  calc
    _ = p*(4*(g*b*c)*(g*a*c)*(g*a*b)) := by ring
    _ = _ := by rw [assemble e]; ring

@[expose] def Either (p : ℕ) : Prop :=
  ∃ a b c, Shape a b c ∧ (Hit 4 p 1 a b c ∨ Hit 4 1 p a b c)

private theorem from_two (hp : p.Prime) (r : Represents p x (p*y) (p*z)) : Either p := by
  obtain ⟨g,a,b,c,_,sh,_,_,_,eq⟩ := two_of_rep hp r
  exact ⟨a,b,c,sh,Or.inl ⟨g,by rw [← eq]; ring⟩⟩

private theorem from_multiple (hp : p.Prime) (r : Represents p x y z) (d : p ∣ x) :
    Either p := by
  obtain ⟨u,rfl⟩ := d
  by_cases dy : p ∣ y
  · obtain ⟨v,rfl⟩ := dy
    exact from_two hp r.flip.swap
  by_cases dz : p ∣ z
  · obtain ⟨v,rfl⟩ := dz
    exact from_two hp r.swap
  obtain ⟨g,a,b,c,_,sh,_,_,_,eq⟩ := one_of_rep hp r dy dz
  exact ⟨a,b,c,sh,Or.inr ⟨g,by rw [← eq]; ring⟩⟩

theorem either_iff (hp : p.Prime) (hm : p%4 = 1) : Solvable p ↔ Either p := by
  constructor
  · rintro ⟨x,y,z,r⟩
    change Represents p x y z at r
    rcases r.some_multiple hp hm with d | d | d
    · exact from_multiple hp r d
    · exact from_multiple hp r.swap d
    · exact from_multiple hp r.flip.swap d
  rintro ⟨a,b,c,sh,⟨g,eq⟩ | ⟨g,eq⟩⟩
  · have hg := Nat.pos_of_mul_pos_left (show 0 < 4*a*b*c*g by
      rw [← eq]; exact Nat.add_pos_left (Nat.mul_pos hp.pos sh.pa) _)
    exact (two_rep hp.pos sh hg (by rw [eq]; ring)).occurs.solvable
  · have hg := Nat.pos_of_mul_pos_left (show 0 < 4*a*b*c*g by
      rw [← eq]; exact Nat.add_pos_left (Nat.mul_pos (by decide) sh.pa) _)
    exact (one_rep hp.pos sh hg (by rw [eq]; ring)).occurs.solvable

theorem divisor_iff (hp : p.Prime) (hm : p%4 = 1) :
    Solvable p ↔ ∃ b c h : ℕ, 0 < b ∧ 0 < c ∧ b.Coprime c ∧ h ∣ b+c ∧
      (4*(b*c) ∣ p+h ∨ 4*(b*c) ∣ 1+p*h) := by
  rw [either_iff hp hm]
  constructor
  · rintro ⟨a,b,c,s,e⟩
    obtain ⟨h,eh⟩ := s.div
    rw [hit_iff s.pa eh,hit_iff s.pa eh,one_mul] at e
    exact ⟨b,c,h,s.pb,s.pc,s.bc,⟨a,by rw [eh,mul_comm]⟩,e⟩
  rintro ⟨b,c,h,hb,hc,co,⟨a,ea⟩,e⟩
  rw [mul_comm h a] at ea
  have pa := Nat.pos_of_mul_pos_right (show 0 < a*h by rw [← ea]; omega)
  refine ⟨a,b,c,⟨pa,hb,hc,co,⟨h,ea⟩⟩,?_⟩
  rwa [hit_iff pa ea,hit_iff pa ea,one_mul]

theorem both_four (hm : p%4 = 1) :
    (∃ a a' b c, Shape a b c ∧ Shape a' b c ∧ Hit 4 p 1 a b c ∧ Hit 4 1 p a' b c) ↔
    ∃ d : ℕ, d ∣ p+1 ∧ d%4 = 3 := by
  rw [complementary_iff (by decide : 2 ≤ 4)]
  have r : p ≡ 1 [MOD 4] := hm
  constructor
  · rintro (bad | ⟨_,d,dv,rem⟩)
    · omega
    · exact ⟨d,dv,by omega⟩
  rintro ⟨d,dv,rem⟩
  exact Or.inr ⟨r,d,dv,by omega⟩

end ErdosStraus.Placement
