import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Recovering the full matrix of products from a pairing

If the columns of I − X C pair to zero with D, the products of the
columns of X with D determine H D by multiplication on the left by Cᵀ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matAdd_zero_left matAdd_congr_matEq transpose_identityMat)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel matMul_sub_left
  matSub_congr_matEq transpose_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matEq_of_matSub_zero {A B b m : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matSub A B b m) (zeroMat b m) b m) :
    Γ ⊢[PRAAx] matEq A B b m :=
  matEq_trans (matEq_symm (matAdd_sub_cancel A B b m))
    (matEq_trans (matAdd_congr_matEq h (matEq_refl B b m)) (matAdd_zero_left B b m))

theorem pairing_retraction (H X C D b m : PTm n)
    (zero : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (matSub (identityMat b) (matMul X C b m b) b b) b b)
        H b b b) D b b m) (zeroMat b m) b m) :
    Γ ⊢[PRAAx] matEq (matMul (transpose C m b) (pairing H X D b m) b m m)
      (matMul H D b b m) b m := by
  let U := transpose C m b
  let V := transpose X b m
  let Y := matMul H D b b m
  have tr := matEq_trans (transpose_matSub (Γ := Γ) (identityMat b) (matMul X C b m b) b b)
    (matSub_congr_matEq (transpose_identityMat b) (transpose_matMul X C b m b))
  have split := matEq_trans (matMul_assoc _ H D b b b m)
    (matEq_trans (matMul_congr_left Y b b m tr) (matMul_sub_left _ _ Y b b m))
  have e := matEq_of_matSub_zero (matEq_trans (matEq_symm split) zero)
  exact matEq_trans (matMul_congr_right U b m m (matMul_assoc V H D m b b m))
    (matEq_trans (matEq_symm (matMul_assoc U V Y b m b m))
      (matEq_trans (matEq_symm e) (matMul_id_left Y b m)))

#print axioms matEq_of_matSub_zero
#print axioms pairing_retraction

end LeanProofs.IPRA.Analysis.RationalMetricPairing
