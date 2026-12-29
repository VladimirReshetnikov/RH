import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing

/-! # Products and scaled projectors under local evaluation

A regular product that is zero, or a scalar multiple of the right
factor, gives the same relation modulo the precision of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_scale)
open RationalBlockTriangular (zeroMat)
open RationalEntryExpansion (cleared)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (modAt bound congrAt of_equal zero_bound from_difference)
open RationalSignedInteger (natCode subst_natCode)
open RationalSlicedFrame (scaled_projector)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation subst_rationalEvaluation)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L A B m e c : PTm n}

def scaledEvaluation (p e m h u L A : PTm n) :=
  rationalEvaluation m h u L (scaleMat (natCode (pw p e)) A (m*h) (m*h))

ipra_subst scaledEvaluation [subst_rationalEvaluation,subst_scaleMat,subst_natCode,subst_ap2]

theorem integral_scaledEvaluation (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] cleared p e A (m*h) (m*h)) :
    Γ ⊢[PRAAx] integralRect p (scaledEvaluation p e m h u L A) m m :=
  integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia

theorem evaluation_zero_product (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (eq : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul A B b b b) (zeroMat b b) b b) :
    Γ ⊢[PRAAx] bound p (matMul (rationalEvaluation m h u L A)
      (rationalEvaluation m h u L B) m m m) m m (ZT.ofNat k) := by
  refine from_difference hp (rationalEvaluation_mul hp hk alg row ia ib ha)
    (of_equal hp ?_ (zero_bound _ _ _ _))
  unfold rationalEvaluation
  ipra_mat_expr [eq]

theorem evaluation_scalar_product (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (eq : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul A B b b b) (scaleMat c B b b) b b) :
    let Y := rationalEvaluation m h u L B
    Γ ⊢[PRAAx] modAt p k (matMul (rationalEvaluation m h u L A) Y m m m) (scaleMat c Y m m) m m := by
  refine congrAt hp (rationalEvaluation_mul hp hk alg row ia ib ha) (matEq_refl _ _ _) ?_
  unfold rationalEvaluation
  ipra_mat_expr [eq]

theorem evaluation_projector (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] cleared p e A (m*h) (m*h)) (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (sq : Γ ⊢[PRAAx] idempotent A (m*h)) :
    let Y := scaledEvaluation p e m h u L A
    Γ ⊢[PRAAx] modAt p k (matMul Y Y m m m) (scaleMat (natCode (pw p e)) Y m m) m m :=
  evaluation_scalar_product hp hk alg row ia ia (isBlockAlgMat_scale _ ha) (scaled_projector _ sq)

#print axioms integral_scaledEvaluation
#print axioms evaluation_zero_product
#print axioms evaluation_scalar_product
#print axioms evaluation_projector

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
