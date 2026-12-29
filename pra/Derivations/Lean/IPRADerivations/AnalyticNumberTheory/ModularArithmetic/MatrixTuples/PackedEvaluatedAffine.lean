import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAffineSolution
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationProduct

/-! # Affine counts after evaluation at a normalized row

The equation W Z + Y = Z T descends to the evaluated matrices at
the same precision. Only W and Z occur on the left of a product,
so the other two matrices may be arbitrary integral tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matMul matEq matEq_symm matEq_refl matEq_trans matMul_congr_left integralRect)
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalMatrixValuation (modAt eqAt symmAt transAt addAt leftAt rightAt)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation readRow inject readRow_integral inject_integral)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L m A B W T Y Z : PTm n}

theorem rationalEvaluation_add (m h u L A B : PTm n) :
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L (matAdd A B (m*h) (m*h)))
      (matAdd (rationalEvaluation m h u L A) (rationalEvaluation m h u L B) m m) m m :=
  matEq_trans (matMul_congr_left (inject m h u) m (m*h) m
    (matMul_add_right (readRow m h L) A B m (m*h) (m*h))) (matMul_add_left _ _ _ _ _ _)

theorem rationalEvaluation_modAt (hp : Γ ⊢[PRAAx] prime p)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (eq : Γ ⊢[PRAAx] modAt p k A B (m*h) (m*h)) :
    Γ ⊢[PRAAx] modAt p k (rationalEvaluation m h u L A) (rationalEvaluation m h u L B) m m :=
  rightAt hp (leftAt hp (readRow_integral m hp il) eq) (inject_integral m hp iu)

theorem rationalEvaluation_affine (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (iw : Γ ⊢[PRAAx] integralRect p W (m*h) (m*h))
    (it : Γ ⊢[PRAAx] integralRect p T (m*h) (m*h))
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h))
    (hw : Γ ⊢[PRAAx] isBlockAlgMat E u m m h W) (hz : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (eq : let b := m*h
      Γ ⊢[PRAAx] modAt p k (matAdd (matMul W Z b b b) Y b b) (matMul Z T b b b) b b) :
    let X := rationalEvaluation m h u L Z
    Γ ⊢[PRAAx] modAt p k
      (matAdd (matMul (rationalEvaluation m h u L W) X m m m) (rationalEvaluation m h u L Y) m m)
      (matMul X (rationalEvaluation m h u L T) m m m) m m := by
  have wz := rationalEvaluation_mul hp hk alg row iw iz hw
  have zt := rationalEvaluation_mul hp hk alg row iz it hz
  have sum := addAt hp wz (eqAt hp (matEq_refl (rationalEvaluation m h u L Y) m m))
  have ev := rationalEvaluation_modAt hp row.andE₁ row.andE₂.andE₁ eq
  exact transAt hp sum (transAt hp (eqAt hp (matEq_symm (rationalEvaluation_add _ _ _ _ _ _)))
    (transAt hp ev (symmAt hp zt)))

theorem evaluated_affine_count_modAt (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (iw : Γ ⊢[PRAAx] integralRect p W (m*h) (m*h))
    (it : Γ ⊢[PRAAx] integralRect p T (m*h) (m*h))
    (iy : Γ ⊢[PRAAx] integralRect p Y (m*h) (m*h))
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h))
    (hw : Γ ⊢[PRAAx] isBlockAlgMat E u m m h W) (hz : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (eq : let b := m*h
      Γ ⊢[PRAAx] modAt p k (matAdd (matMul W Z b b b) Y b b) (matMul Z T b b b) b b) :
    let A := evaluated p k m h u L W
    let B := evaluated p k m h u L T
    Γ ⊢[PRAAx] affineHomCount (pw p k) m m A B (evaluated p k m h u L Y) ≐
      homCount (pw p k) m m A B :=
  affine_count_modAt hp (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ iw)
    (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ it)
    (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ iy)
    (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ iz)
    (rationalEvaluation_affine hp hk alg row iw it iz hw hz eq)

theorem evaluated_affine_count (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (iw : Γ ⊢[PRAAx] integralRect p W (m*h) (m*h))
    (it : Γ ⊢[PRAAx] integralRect p T (m*h) (m*h))
    (iy : Γ ⊢[PRAAx] integralRect p Y (m*h) (m*h))
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h))
    (hw : Γ ⊢[PRAAx] isBlockAlgMat E u m m h W) (hz : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (eq : let b := m*h
      Γ ⊢[PRAAx] matEq (matAdd (matMul W Z b b b) Y b b) (matMul Z T b b b) b b) :
    let A := evaluated p k m h u L W
    let B := evaluated p k m h u L T
    Γ ⊢[PRAAx] affineHomCount (pw p k) m m A B (evaluated p k m h u L Y) ≐
      homCount (pw p k) m m A B :=
  evaluated_affine_count_modAt hp hk alg row iw it iy iz hw hz (eqAt hp eq)

#print axioms rationalEvaluation_add
#print axioms rationalEvaluation_modAt
#print axioms rationalEvaluation_affine
#print axioms evaluated_affine_count_modAt
#print axioms evaluated_affine_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
