import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationRow

/-! Bound the weighted residual on the mesh computed from the original row.
A larger row is used only in the estimate and never changes the schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalSourceCredit (count)

variable {Δ : List (Fm PTm 1)}

/-- Both weighted sums use the prime mask, mesh and horizon of R. -/
theorem principal_residual_le (s : Inputs) (t B I A h r : PTm 1) (R U : ZB) (extra : PTm 1)
    (rows : Δ ⊢[PRAAx] primeMajorant R U
      (count (data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I))+extra)) :
    let fee := principalPrice s t B I A h r R extra
    let z := data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)
    Δ ⊢[PRAAx] zle (principalResidual s t B I A h r R extra)
      ((weighted U (column fee.mesh fee.horizon)).sum (count z+extra) (var 0)) :=
  weighted_column_le R U _ _ _ rows

#print axioms principal_residual_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
