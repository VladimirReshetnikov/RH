import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftBody
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankRightTranslation

/-! # Reindexing the lift by right multiplication

The projector varies the left factor while the input label stays
fixed on the right. At each valid last row, the full sequence of
lookup indices is therefore a permutation of the sequence obtained
by pairing every group label with the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 76000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes reindexes reindexes_model)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args rightIndex rightIndex_at permutes_right)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

namespace PrincipalSlots

def rightData (x k : PTm 1) :=
  pairT k (args (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x))

end PrincipalSlots

open PrincipalSlots (groupSize groupRow rightData unitRow liftBody)

variable {M : PRAModel} {z : M.V} {b x j k : PTm 1}

theorem dominatesAt.permutes_product (hi : dominatesAt M z x)
    (h : lt k (groupSize x) ∈ theory M z) :
    permutes (rightIndex false) (rightIndex true) (groupSize x) (rightData x k) ∈ theory M z := by
  unfold groupSize at h
  ipra_derive [bd := hi.principal_parameters.1,h]
  exact permutes_right bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁ h

theorem dominatesAt.reindex_lift (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) (B : PTm 1) :
    reindexes (liftBody b x j B (unitRow x)) (liftBody b x j B (groupRow x k))
      (rightIndex false) (groupSize x) (var 0) (var 0) (rightData x k) ∈ theory M z := by
  apply reindexes_model
  intro i g
  ipra_derive [e := hi.lift_body_product hr g h B]
  exact (congrInst2 _ (rightIndex_at _ _ _ _ _ _) (.eqRefl _)).eqTrans e

#print axioms dominatesAt.permutes_product
#print axioms dominatesAt.reindex_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
