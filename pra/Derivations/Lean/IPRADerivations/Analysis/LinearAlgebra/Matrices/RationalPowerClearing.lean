import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct

/-! # Clearing powers of a rational matrix at a prime

The cost grows at most linearly with the exponent. An additional
rectangular test on the left can be charged as one more factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra (matMul integralRect_identityMat)
open RationalLocalClearing (clearCost subst_clearCost cost_product cost_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E U k s i a : PTm n}

private theorem cost_step {B : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] le (clearCost p E k s) a)
    (hb : Γ ⊢[PRAAx] le (clearCost p B s s) (i*a)) :
    Γ ⊢[PRAAx] le (clearCost p (matMul E B k s s) k s) (succ i*a) :=
  le_trans (cost_product _ _ _ _ _ _ hp)
    (le_congr (add_comm _ _) (succ_mul _ _).eqSymm (Common.add_le_add hb he))

theorem cost_power (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le (clearCost p U s s) a) :
    Γ ⊢[PRAAx] le (clearCost p (power U s i) s s) (i*a) := by
  ipra_induct i using [subst_clearCost,subst_power]
  · ipra_rw [power_zero] using [subst_clearCost]
    exact le_congr (cost_integral _ _ _ _ hp (integralRect_identityMat _ _ hp)).eqSymm
      (.eqRefl _) (zero_le _)
  · ipra_step [ih] with [hp,hc] using [subst_prime,subst_clearCost,subst_power]
    ipra_rw [power_succ] using [subst_clearCost]
    exact cost_step hp hc ih

theorem cost_after_power (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] le (clearCost p E k s) a)
    (hc : Γ ⊢[PRAAx] le (clearCost p U s s) a) :
    Γ ⊢[PRAAx] le (clearCost p (matMul E (power U s i) k s s) k s) (succ i*a) :=
  cost_step hp he (cost_power hp hc)

#print axioms cost_power
#print axioms cost_after_power

end LeanProofs.IPRA.Analysis.RationalCyclicAction
