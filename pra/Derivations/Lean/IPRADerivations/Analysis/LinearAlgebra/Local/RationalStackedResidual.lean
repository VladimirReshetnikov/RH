import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedDefect
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalResidual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryEnvelope

/-! # The total error in the signed product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1680000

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
open RationalEmbeddedLength (entries_mono)
open RationalFunctionalPairing (residual_bound)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {p : OrderProgram}
variable {n q G Q L B A τ : PTm 1}

theorem PlaceRows.stacked.residual (s : g.stacked M x n q G p.d)
    (t : g.tests M x p n q Q L (Q*B)) (dim : (p.d ≐ two*(n*q)) ∈ theory M x)
    (hq : le one q ∈ theory M x) (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (trace : entries (matSub (scaleMat (natCode Q) τ one p.d)
      (matMul (evenRow p.d) G one p.d p.d) one p.d) one p.d A ∈ theory M x) :
    entries (matSub (scaleMat (natCode (Q*Q)) (form p.E p.d τ) p.d p.d)
      (matMul (dual G p.d) G p.d p.d p.d) p.d p.d)
      p.d p.d (Q*(p.d*(A*p.D) + (n*q)*B)) ∈ theory M x := by
  have output := s.product_error t dim hq (ipra_fact [ord] => ord.andE₂.andE₁)
  ipra_derive [ord,trace,output]
  refine entries_mono (residual_bound ord.andE₂.andE₂.andE₂.andE₁ trace output)
    (le_congr (.eqRefl _) ?_ (le_refl _))
  ipra_ring

#print axioms PlaceRows.stacked.residual

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
