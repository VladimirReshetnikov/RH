import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # Separating the scale on the last rows of a frame product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat blockDiagMat)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matMul_blockDiag_vcat matEq_vcatMat)
open RationalBorderScale (border)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_neg integer_vcat)
open RationalKernelProduct (scalar_rows)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y h r d : PTm n}

def unscaled (x : Coordinates n) (Y h r d : PTm n) :=
  vcatMat (matMul x.constraint Y r d (r+h))
    (matNeg (matMul x.negPart Y h d (r+h)) h (r+h)) r h (r+h)

theorem products_scale (x : Coordinates n) (Y N h r d : PTm n) :
    Γ ⊢[PRAAx] matEq (x.products Y N h r d)
      (matMul (blockDiagMat (identityMat r) (border N h) r h)
        (x.unscaled Y h r d) (r+h) (r+h) (r+h)) (r+h) (r+h) := by
  refine matEq_symm (matEq_trans (matMul_blockDiag_vcat _ _ _ _ r h (r+h))
    (matEq_vcatMat (matMul_id_left _ r (r+h)) ?_))
  exact matEq_trans (matMul_neg_right _ _ h h (r+h))
    (matNeg_congr_matEq (scalar_rows N _ (r+h) h))

theorem integer_unscaled (x : Coordinates n)
    (ic : Γ ⊢[PRAAx] integerRect x.constraint r d)
    (ineg : Γ ⊢[PRAAx] integerRect x.negPart h d)
    (iy : Γ ⊢[PRAAx] integerRect Y d (r+h)) :
    Γ ⊢[PRAAx] integerMatrix (x.unscaled Y h r d) (r+h) :=
  integer_vcat (integer_mul ic iy) (integer_neg (integer_mul ineg iy))

theorem integer_products (x : Coordinates n) (N : PTm n)
    (ic : Γ ⊢[PRAAx] integerRect x.constraint r d)
    (ineg : Γ ⊢[PRAAx] integerRect x.negPart h d)
    (iy : Γ ⊢[PRAAx] integerRect Y d (r+h)) :
    Γ ⊢[PRAAx] integerMatrix (x.products Y N h r d) (r+h) :=
  integer_vcat (integer_mul ic iy) (integer_neg (integer_scale N (integer_mul ineg iy)))

#print axioms products_scale
#print axioms integer_unscaled
#print axioms integer_products

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
