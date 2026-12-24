import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Combinatorics.BellTouchard
import IPRADerivations.DiophantineNumberTheory.CoprimeFactor

/-! # Removing small prime factors from a quotient

For b = t q with t and q coprime, a prime divisor of q cannot divide t.
It therefore suffices to test b at the primes up to C that do not divide t
to prove that q is coprime to C!. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorialAvoidance

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.BellTouchard (not_dvd_fact)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open FactorVector (subst_dvd)
open Fermat (subst_prime)
open Primes (prime fact_pos not_dvd_one_of_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t b C p : PTm n}

def avoids (t b C : PTm n) : Fm PTm n :=
  Fm.all (prime (var 0) ⟶ le (var 0) (Syn.shift C) ⟶
    neg (dvd (var 0) (Syn.shift t)) ⟶ gcd (var 0) (Syn.shift b) ≐ one)

ipra_subst avoids [Syn.shift_subst, Syn.subst_shift, subst_prime, subst_dvd, ↓Gcd.subst_gcd]

theorem avoids_at (avoid : Γ ⊢[PRAAx] avoids t b C) (hp : Γ ⊢[PRAAx] prime p)
    (bound : Γ ⊢[PRAAx] le p C) (miss : Γ ⊢[PRAAx] neg (dvd p t)) :
    Γ ⊢[PRAAx] gcd p b ≐ one := by
  unfold avoids at avoid
  ipra_elim avoid at p with [hp,bound,miss] using [subst_prime, subst_dvd, ↓Gcd.subst_gcd]

theorem prime_le_of_dvd_fact (hp : Γ ⊢[PRAAx] prime p) (d : Γ ⊢[PRAAx] dvd p (fact C)) :
    Γ ⊢[PRAAx] le p C :=
  .orE (lt_or_le C p) (.botE _ ((not_dvd_fact hp.wk C Prf.hyp0).impE d.wk)) Prf.hyp0

theorem quotient_not_dvd (g : Γ ⊢[PRAAx] good t b) (avoid : Γ ⊢[PRAAx] avoids t b C)
    (hp : Γ ⊢[PRAAx] prime p) (bound : Γ ⊢[PRAAx] le p C) :
    Γ ⊢[PRAAx] neg (dvd p (quo b t)) := by
  ipra_enter [d] with [g,avoid,hp,bound]
  have nd := not_dvd_one_of_prime hp
  have cop := avoids_at avoid hp bound (.impI (nd.wk.impE
    (dvd_congr g.andE₂.andE₂.andE₂.wk (gcd_greatest_of_dvd Prf.hyp0 d.wk))))
  have db := dvd_trans_all d (dvd_of_multiple (g.andE₂.andE₂.andE₁.eqTrans (mul_comm _ _)))
  exact nd.impE (dvd_congr cop (gcd_greatest_of_dvd (dvd_refl p) db))

theorem clean (g : Γ ⊢[PRAAx] good t b) (avoid : Γ ⊢[PRAAx] avoids t b C) :
    Γ ⊢[PRAAx] gcd (quo b t) (fact C) ≐ one := by
  have pos := Common.one_le_of_pos (Gcd.gcd_positive_of_right (a := quo b t) (fact_pos (Γ := Γ) C))
  have both := Gcd.gcd_dvd_all (Γ := Γ) (quo b t) (fact C)
  refine .orE (lt_or_eq_of_le pos) ?_ Prf.hyp0.eqSymm
  ipra_branch large with [g,avoid,both]
  have h := Smooth.lpf_two large
  have bound := prime_le_of_dvd_fact h.andE₁ (dvd_trans_all h.andE₂ both.andE₂)
  exact .botE _ ((quotient_not_dvd g avoid h.andE₁ bound).impE (dvd_trans_all h.andE₂ both.andE₁))

#print axioms avoids_at
#print axioms quotient_not_dvd
#print axioms clean

end LeanProofs.IPRA.AnalyticNumberTheory.FactorialAvoidance
