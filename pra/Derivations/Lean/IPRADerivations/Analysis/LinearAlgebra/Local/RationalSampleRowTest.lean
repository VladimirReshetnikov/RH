import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedSampleBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianRowTest

/-! # From coordinate bounds to the Gaussian basis tests -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalFunctionalPairing (RoundedSampleBounds)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalRowEvaluation (norm_standard norm_defect)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {U V Q L Δ J B : PTm 1}

/-- The sum of the two absolute coordinates costs a factor of two
both on individual columns and on their multiplication errors. -/
theorem GaussianRowTest.of_bounds (base : integerBasis p.E p.d ∈ theory M x)
    (iu : integerRect U one p.d ∈ theory M x) (iv : integerRect V one p.d ∈ theory M x)
    (b : RoundedSampleBounds M x p.E p.d U V Q L Δ)
    (size : le (two*L) J ∈ theory M x) (cost : le (two*Δ) B ∈ theory M x) :
    GaussianRowTest M x p U V Q J B := by
  refine ⟨iu,iv,?_,?_⟩
  · intro j hj
    ipra_derive [iu,iv,hj,size,r := b.realRow,s := b.imagRow]
    exact le_trans (norm_standard iu iv r s hj) size
  · intro i j hi hj
    ipra_derive [base,iu,iv,hi,hj,cost,r := b.realProduct,s := b.imagProduct]
    exact le_trans (norm_defect base iu iv r s hi hj) cost

#print axioms GaussianRowTest.of_bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
