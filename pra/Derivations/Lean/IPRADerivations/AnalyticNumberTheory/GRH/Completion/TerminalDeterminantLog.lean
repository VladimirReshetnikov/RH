import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPriceBound

/-! Pass from a logarithmic bound on the powered norm to the literal integer product at any larger price. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under top bottom fits)

variable {Γ : List (Fm PTm 1)}

def logBound (q S D : PTm 1) (a : ZT 1) :=
  under (zabs (numeratorOf (power q S))) (denominatorOf (power q S)) D a

theorem power_of_log (q S D : PTm 1) (a b : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D) (size : Γ ⊢[PRAAx] logBound q S D a)
    (pay : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] powerBound q S D b := by
  let x := zabs (numeratorOf (power q S))
  let y := denominatorOf (power q S)
  have cmp := fits x y D b hd (TerminalLiftKernel.Program.spend hd size pay)
  have hi : Γ ⊢[PRAAx] pw (TerminalPlaceCeiling.top D one b) one ≐ top D b :=
    (pw_one _).eqTrans (pw_one _)
  have lo : Γ ⊢[PRAAx] pw (TerminalPlaceCeiling.bottom D one b) one ≐ bottom D b :=
    (pw_one _).eqTrans (pw_one _)
  exact le_congr ((mul_comm _ _).eqTrans (congrMul lo.eqSymm (.eqRefl _)))
    (congrMul hi.eqSymm (.eqRefl _)) cmp

#print axioms power_of_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
