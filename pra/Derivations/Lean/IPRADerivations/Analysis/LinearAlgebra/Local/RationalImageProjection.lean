import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Projection from a presentation of the image

If P factors through C and Rᵀ = Sᵀ C for invertible S, every section
of Rᵀ induces a projection fixing P. The original section of C recovers
S by restriction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalImageProjection

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (determinant_transpose transpose_identityMat)
open RationalKernelProduct (cancel_left)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P J C S R H b m q : PTm n}

theorem restrict
    (cj : Γ ⊢[PRAAx] matEq (matMul C J q m q) (identityMat q) q q)
    (cs : Γ ⊢[PRAAx] matEq (matMul (transpose C q m) S m q q) R m q) :
    Γ ⊢[PRAAx] matEq (matMul (transpose J m q) R q m q) S q q := by
  have left := matEq_trans (matEq_symm (transpose_matMul C J q m q))
    (matEq_trans (transpose_congr_matEq cj) (transpose_identityMat q))
  exact matEq_trans (matMul_congr_right _ q m q (matEq_symm cs))
    (matEq_trans (matEq_symm (matMul_assoc _ _ S q m q q))
      (matEq_trans (matMul_congr_left S q q q left) (matMul_id_left S q q)))

theorem fixed
    (nz : Γ ⊢[PRAAx] nonzero (determinant S q))
    (cs : Γ ⊢[PRAAx] matEq (matMul (transpose C q m) S m q q) R m q)
    (rh : Γ ⊢[PRAAx] matEq (matMul (transpose R m q) H q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul C (matMul H (transpose R m q) m q m) q m m) C q m := by
  let D := transpose R m q
  have adj := matEq_trans (matEq_symm (transpose_congr_matEq cs))
    (matEq_trans (transpose_matMul _ S m q q) (matMul_congr_right _ q q m (transpose_transpose C q m)))
  have recover := matEq_trans (matEq_symm (matMul_assoc D H D q m q m))
    (matEq_trans (matMul_congr_left D q q m rh) (matMul_id_left D q m))
  refine cancel_left (nonzero_of_rationalEq nz (determinant_transpose S q)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ C _ q q m m))
    (matEq_trans (matMul_congr_left _ q m m (matEq_symm adj)) (matEq_trans recover adj))

theorem project
    (pc : Γ ⊢[PRAAx] matEq (matMul (matMul P J b m q) C b q m) P b m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant S q))
    (cs : Γ ⊢[PRAAx] matEq (matMul (transpose C q m) S m q q) R m q)
    (rh : Γ ⊢[PRAAx] matEq (matMul (transpose R m q) H q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul (matMul P H b m q) (transpose R m q) b q m) P b m := by
  let D := transpose R m q
  let L := matMul P J b m q
  refine matEq_trans (matMul_assoc P H D b m q m) ?_
  refine matEq_trans (matMul_congr_left _ b m m (matEq_symm pc)) ?_
  exact matEq_trans (matMul_assoc L C _ b q m m)
    (matEq_trans (matMul_congr_right L b q m (fixed nz cs rh)) pc)

#print axioms restrict
#print axioms project

end LeanProofs.IPRA.Analysis.RationalImageProjection
