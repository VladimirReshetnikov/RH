import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMapCode
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-! # Determinant of a square Gaussian right map -/

namespace LeanProofs.IPRA.Analysis.GaussianRightMapDeterminant

open_ipra
open GaussianRightMapCode (right_map_square)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalarDet_rightMap (A B m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (rightMap A B m m m) m ≐ qmul (scalarDet A m) (scalarDet B m) := by
  ipra_rw [right_map_square A B m] using [subst_scalarDet]
  exact scalar_det_multiply A B m

#print axioms scalarDet_rightMap

end LeanProofs.IPRA.Analysis.GaussianRightMapDeterminant
