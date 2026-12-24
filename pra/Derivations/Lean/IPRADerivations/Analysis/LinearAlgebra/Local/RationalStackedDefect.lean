import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceStack
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairDefect
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalError

/-! # Adding the multiplication errors in a stacked matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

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
open LeanProofs.IPRA.Foundations.GeneratedModels (decode_rectangle)
open RationalBlockMatrices (subst_subMat)
open RationalFunctionalPairing (error_of_products)
open RationalIntegralBlocks (integerBasis)
open RationalMatrixAlgebra (subst_matEq paired_products)
open RationalRowEvaluation (pair_defect)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {p : OrderProgram}
variable {n q G Q L Δ : PTm 1}

/-- Each adjacent pair contributes an error at most Δ. This uses
only the row slices and is independent of how G was constructed. -/
theorem PlaceRows.stacked.product_error (s : g.stacked M x n q G p.d)
    (t : g.tests M x p n q Q L Δ) (dim : (p.d ≐ two*(n*q)) ∈ theory M x)
    (hq : le one q ∈ theory M x) (base : integerBasis p.E p.d ∈ theory M x) :
    entries (matSub (scaleMat (natCode Q) (form p.E p.d (matMul (evenRow p.d) G one p.d p.d)) p.d p.d)
      (matMul (dual G p.d) G p.d p.d p.d) p.d p.d) p.d p.d ((n*q)*Δ) ∈ theory M x := by
  apply error_of_products
  intro i j hi hj
  have hz : lt zero one ∈ theory M x := by ipra_derive []; exact le_refl one
  refine paired_products _ _ _ _ _ Δ dim hz hj hi hj ?_
  intro b hb
  obtain ⟨u,v,hu,hv,eq⟩ := decode_rectangle hb hq
  obtain ⟨su,sv⟩ := s u v hu hv
  have a := t u v hu hv
  ipra_derive [base,dim,hi,hj,hb,eq,su,sv,iu := a.realRow,iv := a.imagRow,err := a.error i j hi hj]
  refine pair_defect dim hb hi hj ?_ ?_ base iu iv err
  · ipra_rw [eq] using [subst_matEq,subst_subMat]
    exact su
  · ipra_rw [eq] using [subst_matEq,subst_subMat]
    exact sv

#print axioms PlaceRows.stacked.product_error

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
