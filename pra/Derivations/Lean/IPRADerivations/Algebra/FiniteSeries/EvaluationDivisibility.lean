import IPRADerivations.Algebra.FiniteSeries.EvaluationDilation
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.UnivariateDivision

/-! # A single index divisibility test for all linear substitutions -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_divisible_eval (p k F R S d L Z A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z)
    (fixed : Γ ⊢[PRAAx] jetScale (pw p k) F (succ d) one A ≐ A)
    (div : Γ ⊢[PRAAx] indexDivisible p F (succ d) A) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (evalJet (pw p k) F R S d (wordLength d L) Z A) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have eq := jet_dilation_quotient _ _ _ _ _ pos fixed div
  have row := (word_dilation_eval _ _ R S _ _ _ _ _ (pw_one_le pos k) supp hom).eqTrans
    (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) eq)
  ipra_rw [row.eqSymm] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp hk

#print axioms degree_divisible_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
