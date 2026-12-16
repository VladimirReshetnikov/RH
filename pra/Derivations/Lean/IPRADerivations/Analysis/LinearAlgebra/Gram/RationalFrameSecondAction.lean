import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameEmbedding

/-! # Acting by an embedded correction to align the projected middle blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMetricPairing (shiftLift subst_shiftLift)
open RationalLocalInversion (scaleMat subst_scaleMat)

open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H X Z P T d m r s A B M J : PTm n}

def alignedBy (G H E M R A J B P r d m N : PTm n) :=
  let w := r+(d+r)
  let U := eichler G H E M r d
  let R' := top G H E M R A J r d N
  let A' := shiftLift A E (scaleMat (natCode M) J r N) d r N
  matEq (matMul U (stack R A J r d N) w w N) (stack R' A' J r d N) w N ⋏
    matEq (matMul P A' m d N) (matMul P B m d N) m N

ipra_subst alignedBy [subst_eichler,subst_top,subst_shiftLift,subst_scaleMat,subst_natCode,
  subst_matEq,subst_matMul,subst_stack]

theorem align_projection {N : PTm n} (G H R : PTm n)
    (right : Γ ⊢[PRAAx] matEq (matMul P X m d m) (identityMat m) m m)
    (eq : Γ ⊢[PRAAx] matEq (matSub (matMul P A m d N) (matMul P B m d N) m N)
      (matMul Z (scaleMat (natCode M) J r N) m r N) m N) :
    Γ ⊢[PRAAx] alignedBy G H (matMul X Z d m r) M R A J B P r d m N :=
  .andI (eichler_action _ _ _ _ _ _ _ _ _ _) (project_shift right eq)

#print axioms align_projection

end LeanProofs.IPRA.Analysis.RationalSplitColumn
