import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesLift
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Each coefficient of the signed marked sum is a projected value.
The column identity is bounded, so it holds at any model point. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open RationalGaussianEmbedding (embed subst_embed)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (H b l : PTm 1)

theorem projected_reading :
    projectedReads a.base a.Q (a.outputWeights (succ H) b l) (a.markedSamples (succ H))
      (atPoint (integerLiftBody (a.projectedLift H b l)) (var 0)) (pw a.degree a.Q) (var 0)
      ∈ theory M x := by
  unfold projectedReads
  apply bounded
  · exact True.intro
  simp only [slot_inst, Fm.subst_eq, subst_embed, subst_inst2, GaussianRationalFubini.subst_column,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  intro i hi
  change lt i a.words ∈ theory M x at hi
  rw [at_point_value,slot_inst,integer_lift_body_at,projected_lift_at]
  exact of_derivation (ipra_uses [hi]) (a.value_column (succ H) b l i Prf.hyp0)

theorem projected_schur_at (v : PTm 1) :
    (embed (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift H b l) (var 0)) v (var 0)) ≐
      a.projected (a.outputWeights (succ H) b l) (a.markedSamples (succ H)) v (pw a.degree a.Q))
      ∈ theory M x := by
  exact of_derivation (ipra_uses [a.projected_reading (M := M) (x := x) H b l])
    (a.pivot_projection _ _ _ _ _ _ Prf.hyp0)

#print axioms projected_reading
#print axioms projected_schur_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
