import IPRADerivations.Algebra.FiniteSeries.EvaluationOrder
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.FrobeniusMonomial

/-! # Evaluate the common Frobenius solution at any argument of sufficient order -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem eval_linear_frobenius (p F R S d N X e Z a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] le one e)
    (low : Γ ⊢[PRAAx] jetVanish p F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    let P := jetPower p F R S N
    let Y := evalJet p F R S d N Z (linearFrobeniusSeries p F R S d X e)
    Γ ⊢[PRAAx] jetVanish p F N Y a ⋏
      (Y ≐ jetAdd p F N (P (jetAct p F R S N X Z) one) (P Y (pw p e))) := by
  have sol := linear_frobenius_series p F R S d X e hp hF hR he
  have ord := eval_jet_vanish p F R S d N Z _ a one low sol.andE₁ (Common.one_le_succ d)
  ipra_rw [Common.mul_one_right] at ord using [subst_jetVanish]
  refine .andI ord ?_
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) sol.andE₂).eqTrans ?_
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)).eqTrans ?_
  exact jet_add_congr _ _ _ (eval_jet_first_power _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR low cut)
    (eval_jet_power _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR low cut)

#print axioms eval_linear_frobenius

end LeanProofs.IPRA.Algebra.FiniteSeries
