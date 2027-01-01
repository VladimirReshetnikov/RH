import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryPivots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightFibers

/-! # The auxiliary projection as one coded matrix

Use the common lift grid with right factor zero. Its row at h has
the labels used by the marked projection at that same row. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 83000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell gridLabels grid_labels_at)
open GaussianRationalFiniteSum (termsEqual)
open PrincipalSlots (groupSize groupRow liftBody liftGrid lift_grid_at markedWeight markedParameter)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (embed_congr)
open RationalProjectedEnergy.Regular (classIndicator classGrid class_grid_specialize)

def projectionGrid (b : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  classGrid (liftGrid b x b) markedWeight (rowCount b x) (liftCount b x)
    (groupSize x) (inst1 markedParameter x) zero x

theorem projection_grid_at {M : PRAModel} {z : M.V} {b h a : PTm 1}
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z)
    (ha : lt a (liftCount b (var 0)) ∈ theory M z) :
    (cell (projectionGrid b) h a ≐ projectionEntry b h a) ∈ theory M z := by
  let x : PTm 1 := var 0
  have same : termsEqual (gridLabels (liftGrid b x b)) (liftBody b x h b (groupRow x zero))
      (groupSize x) (pairT (pairT h zero) x) x ∈ theory M z := by
    unfold termsEqual
    ipra_model_enter gen [t,_ht] using [Fm.subst_eq,subst_inst2]
    rw [← lift_grid_at b x b t h zero]
    ipra_derive []
    exact grid_labels_at _ _ _ _ _
  ipra_derive [hh,ha,same,p := hx.projected_lift_at hh hx.group_size_pos ha classIndicator b zero]
  exact (class_grid_specialize (liftGrid b x b) markedWeight (liftBody b x h b (groupRow x zero))
    (groupSize x) (inst1 markedParameter x) zero x x hh ha same).eqTrans
      (embed_congr (multiply_congr (.eqRefl _) p.eqSymm))

#print axioms projection_grid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
