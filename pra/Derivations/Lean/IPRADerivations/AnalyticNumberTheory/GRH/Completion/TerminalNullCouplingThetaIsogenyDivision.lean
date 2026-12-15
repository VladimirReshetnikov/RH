import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectInverse
import IPRADerivations.Algebra.FiniteSeries.DividedParameter

/-! # The normalized quotient of a rescaled parameter

Keep the quotient at the original precision. Its dilation recovers
each coefficient as soon as divisibility holds at that index. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries (dividedParameter subst_dividedParameter
  divided_parameter_at divided_parameter_normal divided_parameter_dilation)

theorem project_divided_parameter (q p D I R S U V d A j : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] entry (projectJet p I (succ d) (dividedParameter q p D d A)) j ≐
      scalarVector p I one (quotientVector (pw p j) D (entry A j)) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,_,hi,_,_,_,_,_⟩
  exact project_divided_at q p D I d A j (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hq) div hi hj

#print axioms project_divided_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
