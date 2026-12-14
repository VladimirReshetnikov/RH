import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeRows

/-! # Clearing either coordinate of the history

Applying the derivative weights to one column of the raw history
gives the same result as reading that column of the cleared history. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem derivative_map_X (p k F N H : PTm n) :
    Γ ⊢[PRAAx] derivativeMap p k F (succ N) (sequence readX (succ N) H) ≐
      sequence readX (succ N) (derivativeRows p k F N H) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_derivativeMap,subst_sequence,subst_derivativeRows]
  refine (derivative_map_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (sequence_decode readX hi)).eqTrans ?_
  exact ((sequence_decode readX hi).eqTrans
    (readX_row (derivative_row_at _ _ _ _ _ _ (Common.le_of_lt_succ hi)))).eqSymm

theorem derivative_map_Y (p k F N H : PTm n) :
    Γ ⊢[PRAAx] derivativeMap p k F (succ N) (sequence readY (succ N) H) ≐
      sequence readY (succ N) (derivativeRows p k F N H) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_derivativeMap,subst_sequence,subst_derivativeRows]
  refine (derivative_map_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (sequence_decode readY hi)).eqTrans ?_
  exact ((sequence_decode readY hi).eqTrans
    (readY_row (derivative_row_at _ _ _ _ _ _ (Common.le_of_lt_succ hi)))).eqSymm

#print axioms derivative_map_X
#print axioms derivative_map_Y

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
