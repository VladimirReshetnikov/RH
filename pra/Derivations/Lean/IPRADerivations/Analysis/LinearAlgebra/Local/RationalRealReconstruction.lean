import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedResidual
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEvaluationMatrixBound

/-! # Reconstructing a pairing from a sum of real rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalEmbeddedLength (entries)
open RationalFunctionalPairing (form)
open RationalMatrixAlgebra (matMul)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)
open RationalSignedTranspose (dual evenRow)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)
open RationalSignedTranspose (entries_dual)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {p : OrderProgram}
variable {n q Q L B A τ : PTm 1}

/-- The sole additional numerical test is on one row. The dual and the
full residual matrix are constructed from the given evaluations. -/
theorem PlaceRows.tests.reconstruct (t : g.tests M x p n q Q L (Q*B))
    (dim : (p.d ≐ two*(n*q)) ∈ theory M x) (hq : le one q ∈ theory M x)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (trace : entries (matSub (scaleMat (natCode Q) τ one p.d)
      (matMul (evenRow p.d) (g.matrix p.d q) one p.d p.d) one p.d) one p.d A ∈ theory M x) :
    ∃ Y E, entries Y p.d p.d L ∈ theory M x ∧
      entries E p.d p.d (Q*(p.d*(A*p.D) + (n*q)*B)) ∈ theory M x ∧
      matEq (scaleMat (natCode (Q*Q)) (form p.E p.d τ) p.d p.d)
        (matAdd (matMul Y (g.matrix p.d q) p.d p.d p.d) E p.d p.d) p.d p.d ∈ theory M x := by
  have cap := (t.matrix_bounds dim hq).2
  have residual := (g.matrix_stacked dim).residual t dim hq ord trace
  refine ⟨_,_,ipra_fact [cap] => entries_dual cap,residual,?_⟩
  ipra_derive []
  ipra_mat_expr

#print axioms PlaceRows.tests.reconstruct

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
