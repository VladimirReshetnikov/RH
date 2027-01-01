import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCoordinateImages

/-! # A dimension bound from evaluations of products of minors

Each test input gives a flag vector in the span of the same m columns.
Apply the adjoint of the identity minors to read any list of valid
selectors. If the resulting evaluations give all k coordinate vectors,
the span requires at least k columns. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (same assoc pre read)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingDiagramRows (diagramRowValid increasingFillings)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

theorem evaluation_bound {M : PRAModel} {z : M.V} {D d : PTm 1}
    (F X m k : PTm 1) (gen : Generated M z) (hd : fillingValid D d ∈ theory M z)
    (valid : ∀ i, lt i k ∈ theory M z → diagramRowValid D (entry X i) d ∈ theory M z) :
    let b := retainedFillingCount D d
    (∀ j, lt j k ∈ theory M z → ∃ W Y,
      same (rightMap F Y b m one) (vector D W d) b one ∈ theory M z ∧
      ∀ i, lt i k ∈ theory M z → (value D W (entry X i) (columns D d) d ≐ delta i j) ∈ theory M z) →
    le k m ∈ theory M z := by
  intro b hit
  let U := matrix D (identityInputs D d) d (increasingFillings D d) X b k
  let R := adjoint U b k
  refine GaussianCoordinateImages.dimension (A := rightMap R F k b m) gen ?_
  intro j hj
  obtain ⟨W,Y,factor,test⟩ := hit j hj
  refine ⟨Y,?_⟩
  intro i hi
  ipra_derive [hi,hd,factor,row := valid i hi,e := test i hi]
  exact (read (assoc R F Y k b m one) hi (le_refl one)).eqTrans
    ((read (pre R k factor) hi (le_refl one)).eqTrans ((adjoint_vector_at W hd hi row).eqTrans e))

#print axioms evaluation_bound

end LeanProofs.IPRA.Analysis.GaussianFillingAction
