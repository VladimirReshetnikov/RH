import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition

/-! # Determinants of equal actions and their compositions -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.Analysis.RationalSquareComposition

open_ipra
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalarDet scalar_det_congr)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianTranslatedNonconstant (recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem det_same {A B m : PTm n} (h : Γ ⊢[PRAAx] same A B m) :
    Γ ⊢[PRAAx] scalarDet A m ≐ scalarDet B m := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [h] using [subst_same]
  exact equal_values_of_recode_equal _ _ (recode_congr (get h hi hj))

theorem det_mul (A B m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (mul A B m) m ≐ qmul (scalarDet A m) (scalarDet B m) := by
  refine Prf.eqTrans (det_same ?_) (scalar_det_multiply A B m)
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_mul,subst_matrixProduct]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (product_lookup _ _ _ _ _ hi hj).eqSymm

#print axioms det_same
#print axioms det_mul

end LeanProofs.IPRA.Analysis.RationalSquareComposition
