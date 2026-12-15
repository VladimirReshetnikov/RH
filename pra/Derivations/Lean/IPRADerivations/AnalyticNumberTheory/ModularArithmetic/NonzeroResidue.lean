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
  .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (ha.wk.wk.impE .hyp0) (hb.wk.wk.impE .hyp0))

theorem not_dvd_of_lt {c p : PTm n} (hc : Γ ⊢[PRAAx] le one c) (hlt : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] neg (rem c p ≐ zero) := by
  have pos := Common.pos_of_one_le (le_trans hc (le_of_lt hlt))
  refine .impI ?_
  have eq : (rem c p ≐ zero) :: Γ ⊢[PRAAx] c ≐ zero := (Division.div_mod_of_lt pos.wk hlt.wk).andE₂.eqSymm.eqTrans Prf.hyp0
  exact lt_irrefl zero _ (le_congr (.eqRefl one) eq hc.wk)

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
