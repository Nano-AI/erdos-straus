module

public import ErdosStraus.MixedNormalize
import Mathlib.Tactic.NormNum.Prime

/-!
Examples where different factorizations make the difference. The prime
391441 lies in the progression 1 modulo 840. The verification uses no
search over triples or divisors up to 391442.
-/
public section
namespace ErdosStraus.Mixed

private theorem prime_three {n : ℕ} (h : n%4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q%4 = 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases rem : q%4 = 3
    · exact ⟨q,pq,dq,rem⟩
    obtain ⟨v,rfl⟩ := dq
    have pv : 0 < v := Nat.pos_of_mul_pos_left (by omega : 0 < q*v)
    have lt : v < q*v := by simpa using Nat.mul_lt_mul_of_pos_right pq.one_lt pv
    have rq : q%4 = 1 := by
      have odd := pq.eq_two_or_odd
      rcases odd with rfl | oq
      · omega
      · omega
    rw [Nat.mul_mod,rq,one_mul,Nat.mod_mod] at h
    obtain ⟨r,pr,d,hr⟩ := ih v lt h
    exact ⟨r,pr,dvd_mul_of_dvd_right d _,hr⟩

theorem prime_criterion {n : ℕ} :
    (∃ d : ℕ, d ∣ n ∧ d%4 = 3) ↔ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q%4 = 3 := by
  constructor
  · rintro ⟨d,dn,rem⟩
    obtain ⟨q,pq,dq,rq⟩ := prime_three rem
    exact ⟨q,pq,dvd_trans dq dn,rq⟩
  · rintro ⟨q,_,d,h⟩
    exact ⟨q,d,h⟩

namespace Example
set_option maxHeartbeats 1000000

private theorem misses {q r : ℕ} (hq : q.Prime) (qr : q%4 = 3)
    (hr : r.Prime) (rr : r%4 ≠ 3) : ¬q ∣ r := by
  intro d
  exact rr (((Nat.prime_dvd_prime_iff_eq hq hr).mp d) ▸ qr)

theorem small : Nat.Prime 337 ∧ Shared 337 90 ∧
    ¬∃ d : ℕ, d ∣ 337+1 ∧ d%4 = 3 := by
  refine ⟨by norm_num,⟨5,18,2,45,23,47,by decide⟩,?_⟩
  rw [prime_criterion,show 337+1 = 2*13*13 by decide]
  rintro ⟨q,hq,dq,rem⟩
  simp only [hq.dvd_mul,misses hq rem (by norm_num : Nat.Prime 2) (by decide),
    misses hq rem (by norm_num : Nat.Prime 13) (by decide),or_self] at dq

theorem large : Nat.Prime 391441 ∧ 391441%840 = 1 ∧ Shared 391441 1748 ∧
    ¬∃ d : ℕ, d ∣ 391441+1 ∧ d%4 = 3 := by
  refine ⟨by norm_num,by decide,⟨19,92,4,437,111,63,by decide⟩,?_⟩
  rw [prime_criterion,show 391441+1 = 2*17*29*397 by decide]
  rintro ⟨q,hq,dq,rem⟩
  simp only [hq.dvd_mul,misses hq rem (by norm_num : Nat.Prime 2) (by decide),
    misses hq rem (by norm_num : Nat.Prime 17) (by decide),
    misses hq rem (by norm_num : Nat.Prime 29) (by decide),
    misses hq rem (by norm_num : Nat.Prime 397) (by decide),or_self] at dq

theorem no_common_pair : Solvable 391441 ∧
    ¬∃ a f b c, Placement.Shape a b c ∧ Placement.Shape f b c ∧
      Placement.Hit 4 391441 1 a b c ∧ Placement.Hit 4 1 391441 f b c := by
  obtain ⟨hp,_,hit,miss⟩ := large
  rw [Placement.both_four (by decide : 391441%4 = 1)]
  exact ⟨hit.solvable hp (by decide),miss⟩

end Example
end ErdosStraus.Mixed
