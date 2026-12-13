import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationResidues

/-! A rational pairing integral at p vanishes after multiplication by its common scale, at the order of that scale. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_normalize sDivisible_add sDivisible_multiply
  sDivisible_congr_exp sDivisible_zero_exp sDivisible_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rem_of_integral (p K D t z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (order : Γ ⊢[PRAAx] Valuation.val p D ≐ K)
    (it : Γ ⊢[PRAAx] integral p t)
    (h : Γ ⊢[PRAAx] agreesAt p K (multiply (natCode D) t) (natCode z)) :
    Γ ⊢[PRAAx] rem z (pw p K) ≐ zero := by
  have d : Γ ⊢[PRAAx] sDivisible p (Valuation.val p D) (natCode D) :=
    sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
      (dvd_congr (zabs_ofNat _).eqSymm Valuation.val_dvd)
  have hD := sDivisible_congr_exp p _ ((add_zero _).eqTrans order)
    (sDivisible_multiply hp d (sDivisible_zero_exp it))
  have hz : Γ ⊢[PRAAx] sDivisible p K (natCode zero) :=
    sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
      (dvd_congr (zabs_ofNat _).eqSymm (rem_zero _))
  have e := agree_chain hp (VectorJet.reverse_agreement hp h)
    (show Γ ⊢[PRAAx] agreesAt p K (multiply (natCode D) t) (natCode zero) from
      sDivisible_add hp hD (sDivisible_negative hp hz))
  exact (SourceEvaluation.ordered hp (zero_le z) e).eqTrans (rem_zero _)

#print axioms rem_of_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
