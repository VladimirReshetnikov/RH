import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReturnSupport
import IPRADerivations.Algebra.FiniteSeries.TaylorDilation

/-! # Identify the returned exponent before any reduction

A left inverse of the embedding returns the explicit cyclic sum.
Its normalization is automatic because the common weight is
applied by a scalar action on the entire sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem observed_trace (g v u : PTm 2) (q D B T F R S Z d L t m K a w l y z U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (split : Γ ⊢[PRAAx] splitCoeffMap g v q D B T F R S y z)
    (sca : Γ ⊢[PRAAx] homNatScale g q D q F y) :
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let W := copyWeights m w (constantWeights m l)
    Γ ⊢[PRAAx] observedSum v (coeffChain u g) q F R S d L P (w*m) W z (pairT U y) ≐
      tracedSum u q D B T d L t m K a w l U := by
  intro P W
  have eq := cyclic_weighted g u q D B T F R S Z d L t m K a w l y U hq split.andE₁
    split.andE₂.andE₁ hm hL hz split.andE₂.andE₂.andE₁ sca
  refine (jet_map_congr v (wordLength d L) z eq.eqSymm).eqTrans ?_
  refine jet_map_retraction g v q D y z _ _ split.andE₂.andE₂.andE₂.andE₁ ?_
  exact (jet_scale_comp q D _ one l _ (le_trans Common.one_le_two hq)).eqTrans
    (jet_scale_congr _ _ _ (one_mul l) (.eqRefl _))

#print axioms observed_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
