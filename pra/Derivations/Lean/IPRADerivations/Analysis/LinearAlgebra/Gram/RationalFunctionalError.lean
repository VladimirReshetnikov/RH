import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalLinearity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryError

/-! # Estimating a pairing through reassociated products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArithmetic (multiply)
open RationalDivision (subtract subtract_congr multiply_rationalEq_congr rationalEq_refl)
open RationalEmbeddedLength (entries)
open RationalGaussianEmbedding (embed embed_congr bounded_abs_iff)
open RationalMatrixAlgebra (matMul)
open RationalMatrixMagnitude (entries_of_cells)
open RationalMatrixScaling (scaleMat scaleMat_at)
open RationalMatrixTraceAndProjectors (matSub matSub_at)

variable {M : PRAModel} {x : M.V} {d E b G c Y H : PTm 1}

/-- Reassociate the products before estimating the error. The two
inner sums can then be compared at matching indices. -/
theorem error_of_products (products : ∀ i j, lt i d ∈ theory M x → lt j d ∈ theory M x →
    bounded (embed (subtract
      (multiply c (cell (matMul b (matMul G (entry E i) d d d) one d d) zero j))
      (cell (matMul Y G d d d) i j))) H one ∈ theory M x) :
    entries (matSub (scaleMat c (form E d (matMul b G one d d)) d d)
      (matMul Y G d d d) d d) d d H ∈ theory M x := by
  apply entries_of_cells
  intro i j hi hj
  ipra_derive [hi,hj,h := products i j hi hj]
  apply (bounded_abs_iff _ _ (le_refl one)).iffMp
  have eq := multiply_rationalEq_congr (rationalEq_refl c) (form_product E d b G hi hj)
  refine bound_congr (embed_congr (Prf.eqSymm ?_)) (.eqRefl _) (.eqRefl _) h
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (subtract_congr ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans eq) (.eqRefl _))

#print axioms error_of_products

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
