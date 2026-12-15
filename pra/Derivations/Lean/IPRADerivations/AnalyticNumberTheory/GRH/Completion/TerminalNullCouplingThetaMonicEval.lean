import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftBasis
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation

/-! # Evaluating a packed polynomial at a monic packet element

Read the F coefficients of A as natural scalars and sum their multiples
of the powers of X in the target packet. The two packet widths can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev monicEvalTerm : PTm 2 := packedEvalTerm
abbrev monicEval (q J r s X F A : PTm n) := packedEval q J r s X F A
ipra_subst monicEval [subst_packedEval]

abbrev monicEvalData (q J r s X F : PTm n) := packedEvalData q J r s X F
ipra_subst monicEvalData [subst_packedEvalData]

abbrev monicEvalBody : PTm 2 := packedEvalBody

theorem monic_eval_zero (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicEval q J r s X F (digitRows q F zero) ≐ digitRows q J zero := by
  refine packed_eval_zero _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] using [subst_digitRows]
  exact zero_coordinates_at _ _ _ (packed_zero_coordinates _ _) hi

theorem monic_eval_add (q J r s X F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicEval q J r s X F (sumVector q F A B) ≐
      sumVector q J (monicEval q J r s X F A) (monicEval q J r s X F B) := by
  refine packed_eval_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] using [subst_sumVector]
  exact sum_vector_at _ _ _ _ _ hi

theorem monic_eval_scale (q J r s X F a A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicEval q J r s X F (scalarVector q F a A) ≐
      scalarVector q J a (monicEval q J r s X F A) := by
  refine packed_eval_scale _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] using [subst_scalarVector]
  exact scalar_vector_at _ _ _ _ _ hi

#print axioms monic_eval_zero
#print axioms monic_eval_add
#print axioms monic_eval_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
