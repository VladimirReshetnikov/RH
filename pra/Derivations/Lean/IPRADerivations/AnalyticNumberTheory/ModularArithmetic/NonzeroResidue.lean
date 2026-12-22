import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Nonzero residues and their inverses at a prime -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_congr_left {a1 a2 p : PTm n} (h : Γ ⊢[PRAAx] a1 ≐ a2) :
    Γ ⊢[PRAAx] rem a1 p ≐ rem a2 p :=
  congrAp2 remF h (.eqRefl p)

theorem prime_not_dvd_mul {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] neg (rem a p ≐ zero)) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (a*b) p ≐ zero) :=
  .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (ha.wk.impOpen) (hb.wk.impOpen))

alias not_dvd_of_lt := Common.not_dvd_of_lt

theorem prime_inverse_of_lt {p a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] le one a) (ltp : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] rem (a * PowerResidue.res a p one) p ≐ one :=
  (PowerResidue.res_spec hp.andE₁
    (Euler.cop_comm' hp.andE₁ (gcd_prime hp (not_dvd_of_lt ha ltp)))).eqTrans
    (Euler.rem_small hp.andE₁ hp.andE₁)

#print axioms rem_congr_left
#print axioms prime_not_dvd_mul
#print axioms not_dvd_of_lt
#print axioms prime_inverse_of_lt

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
