import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Multiplying a scaled relation in a commutative algebra -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalSelectedTests (algMul_left_comm)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d T X Z m : PTm n}

theorem scale_product (U : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d T X) (scaleMat (natCode m) Z d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d T (algMul E d U X))
      (scaleMat (natCode m) (algMul E d U Z) d one) d one :=
  ipra_chain matEq_trans [algMul_left_comm comm T U X,
    matMul_congr_right (regRep E d U) d d one eq,
    scaleMat_mul_left (natCode m) (regRep E d U) Z d d one]

#print axioms scale_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
