module

public import ErdosStraus.FlipRigid
public import ErdosStraus.CheckRound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An exact exclusion certificate when p−1 has a large prime factor.
The remaining finite calculation has one row per ordered coprime pair
with ab dividing the small cofactor. All divisor lists are justified
by prime factorizations with checked prime proofs.
-/
public section
namespace ErdosStraus.Flip
open CheckRound
variable {p m a b s n q : ℕ}

theorem Hit.restrict (f : Hit m p a b s) (hp : 1 < p) (e : p = 1+m*n*q)
    (prime : q.Prime) (large : (n+2)*(n+2+m) < m^2*q) : a*b ∣ n := by
  obtain ⟨d,pd,ed⟩ := f.modulus hp
  have core : a*b*d = n*q := by
    apply Nat.eq_of_mul_eq_mul_left f.pm
    have eq := Nat.add_left_cancel (ed.symm.trans e)
    simpa only [mul_assoc] using eq
  have dq : q ∣ a*b*d := ⟨n,core.trans (mul_comm _ _)⟩
  rcases prime.dvd_mul.mp dq with div | div
  · have le := Nat.le_of_dvd (Nat.mul_pos f.pa f.pb) div
    have dn : d ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ prime.pos
      rw [← core,mul_comm d q]
      exact Nat.mul_le_mul_right d le
    have hi := (f.sharp hp ed).1
    rw [mul_assoc (m^2)] at hi
    exact (large.not_ge ((Nat.mul_le_mul_left _ le).trans
      (hi.trans (Nat.mul_le_mul (by omega) (by omega))))).elim
  · obtain ⟨v,ev⟩ := div
    refine ⟨v,Nat.eq_of_mul_eq_mul_right prime.pos ?_⟩
    rw [← core,ev]; ring

namespace Cert

@[expose] def Clean (p : ℕ) (key : ℕ × ℕ) : Prop :=
  ∀ s : ℕ, s ∣ p*key.1+key.2 →
    ¬(4*key.1*key.2 ∣ s+1 ∨ 4*key.1*key.2 ∣ s+p)

@[expose] def Clear (p n : ℕ) : Prop := ∀ a b : ℕ, a.Coprime b → a*b ∣ n → Clean p (a,b)

theorem row (fs : List ℕ) (prime : Primes fs) (fac : p*a+b = fs.prod)
    (test : ∀ s ∈ products fs, ¬(4*a*b ∣ s+1 ∨ 4*a*b ∣ s+p)) :
    Clean p (a,b) := by
  intro s dv
  exact test _ (member prime (fac ▸ dv))

theorem clear (ns : List ℕ) (keys : List (ℕ × ℕ)) (prime : Primes ns) (fac : n = ns.prod)
    (enough : ∀ a ∈ products ns, ∀ b ∈ products ns, a.Coprime b → a*b ∣ n → (a,b) ∈ keys)
    (rows : ∀ k ∈ keys, Clean p k) : Clear p n := by
  intro a b co dv
  have da := dvd_trans (dvd_mul_right a b) dv
  have db := dvd_trans (dvd_mul_left b a) dv
  exact rows _ (enough _ (member prime (fac ▸ da)) _ (member prime (fac ▸ db)) co dv)

theorem no_weak (hp : 1 < p) (e : p = 1+n*q) (prime : q.Prime)
    (large : (n+2)*(n+3) < q) (pass : Clear p n) : ¬WeakExists p := by
  rintro ⟨a,b,s,f⟩
  have d := f.restrict hp (show p = 1+1*n*q by rwa [one_mul]) prime
    (by rwa [one_pow,one_mul,show n+2+1 = n+3 by omega])
  exact pass _ _ f.ab d s f.div f.target

theorem no_flip (hp : 1 < p) (e : p = 1+4*n*q) (prime : q.Prime)
    (large : (n+2)*(n+6) < 16*q) (pass : Clear p n) : ¬Exists 4 p := by
  rintro ⟨a,b,s,f⟩
  have d := f.restrict hp e prime (by rwa [show n+2+4 = n+6 by omega])
  exact pass _ _ f.ab d s f.div (.inl f.two)

end Cert
end ErdosStraus.Flip
