import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakEnvelope
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianPlaces

/-! # Evaluation sizes respect place indices and column equality -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul_congr_right product_code cell_congr)
open RationalRowEvaluation (evaluate)

variable {M : PRAModel} {x : M.V} {d i j k l v w : PTm 1}

theorem PlaceRows.size_at (g : PlaceRows) (d Q R U η i j v : PTm 1) :
    (gaussianSizes (g.read d) Q R U η).atCell i j v = g.size d i j v := by
  rw [gaussianSizes_at,g.read_at]
  rfl

theorem PlaceRows.size_congr (g : PlaceRows) (d v : PTm 1)
    (ei : (i ≐ k) ∈ theory M x) (ej : (j ≐ l) ∈ theory M x) :
    (g.size d i j v ≐ g.size d k l v) ∈ theory M x := by
  rw [← g.size_at d one one one one,← g.size_at d one one one one]
  exact PlaceSizes.congr _ _ ei ej

/-- Products use normalized rational entries, so there is no need to
choose canonical representatives for the input columns. -/
theorem PlaceRows.size_matEq (g : PlaceRows) (i j : PTm 1)
    (eq : matEq v w d one ∈ theory M x) :
    (g.size d i j v ≐ g.size d i j w) ∈ theory M x := by
  have e : (evaluate (g.real i j) (g.imag i j) d v ≐
      evaluate (g.real i j) (g.imag i j) d w) ∈ theory M x := by
    ipra_derive [eq]
    have h (Y : PTm 1) := congrFst (cell_congr
      (product_code (matMul_congr_right Y one d one eq)) (.eqRefl zero) (.eqRefl zero))
    have a := h (g.real i j)
    have b := h (g.imag i j)
    exact congrPairT (congrPairT (congrFst a) (congrSnd a)) (congrPairT (congrFst b) (congrSnd b))
  exact ipra_fact [e] => GaussianL1.norm1_equal (GaussianRootAlgebra.equal_of_code e)

#print axioms PlaceRows.size_at
#print axioms PlaceRows.size_congr
#print axioms PlaceRows.size_matEq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
