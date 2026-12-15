import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftBasis
import IPRADerivations.Algebra.FiniteSeries.CoordinateEvaluation

/-! # Evaluating a packed polynomial at a monic packet element

Read the F coefficients of A as natural scalars and sum their multiples
of the powers of X in the target packet. The two packet widths can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients (monic_eval_basis monic_eval_unit monic_eval_generator monic_eval_self)
open LeanProofs.IPRA.Algebra.FiniteSeries
variable {n : ℕ}

abbrev monicEvalTerm : PTm 2 := packedEvalTerm
abbrev monicEval (q J r s X F A : PTm n) := packedEval q J r s X F A
ipra_subst monicEval [subst_packedEval]

abbrev monicEvalData (q J r s X F : PTm n) := packedEvalData q J r s X F
ipra_subst monicEvalData [subst_packedEvalData]

abbrev monicEvalBody : PTm 2 := packedEvalBody

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
