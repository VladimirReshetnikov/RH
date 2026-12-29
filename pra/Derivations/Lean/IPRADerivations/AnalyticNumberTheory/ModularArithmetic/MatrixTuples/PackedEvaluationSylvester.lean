import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationLabel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedAction

/-! # Evaluating a cleared Sylvester equation

Each product passes to the quotient defined by the normalized row.
The evaluated equation keeps both copies of the projector scale
on the action terms and the original multiplier on the label. -/

set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (matAdd)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (modAt congrAt transAt scaleAt addAt eqAt symmAt)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (sandwich twice)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation evaluation_scale)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L m A B W Z X H e : PTm n}

theorem rationalEvaluation_twice_product (e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) :
    let b := m*h
    let Y := matMul (rationalEvaluation m h u L A) (rationalEvaluation m h u L B) m m m
    Γ ⊢[PRAAx] modAt p k (twice p e Y m)
      (rationalEvaluation m h u L (twice p e (matMul A B b b b) b)) m m := by
  have hmul := rationalEvaluation_mul hp hk alg row ia ib ha
  refine congrAt hp (scaleAt (pw p e) hp (scaleAt (pw p e) hp hmul)) (matEq_refl _ _ _) ?_
  unfold rationalEvaluation twice
  ipra_mat_expr

theorem rationalEvaluation_sylvester (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h))
    (iw : Γ ⊢[PRAAx] integralRect p W (m*h) (m*h))
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h))
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (hw : Γ ⊢[PRAAx] isBlockAlgMat E u m m h W)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (eq : let b := m*h
      let Y := sandwich (pw p e) A (matKron X (identityMat h) m m h h) b
      Γ ⊢[PRAAx] matEq (matAdd (twice p e (matMul W Z b b b) b) (scaleMat (natCode H) Y b b) b b)
        (twice p e (matMul Z W b b b) b) b b) :
    let w := rationalEvaluation m h u L W
    let z := rationalEvaluation m h u L Z
    let y := sandwich (pw p e) (rationalEvaluation m h u L A) X m
    Γ ⊢[PRAAx] modAt p k (matAdd (twice p e (matMul w z m m m) m) (scaleMat (natCode H) y m m) m m)
      (twice p e (matMul z w m m m) m) m m := by
  have wz := rationalEvaluation_twice_product e hp hk alg row iw iz hw
  have zw := rationalEvaluation_twice_product e hp hk alg row iz iw hz
  have lab := rationalEvaluation_sandwich (pw p e) hp hk alg row ia ha ix
  have right := transAt hp (eqAt hp (evaluation_scale _ _ _ _ _ _)) (scaleAt H hp lab)
  have sum := addAt hp wz (symmAt hp right)
  have ev := rationalEvaluation_modAt hp row.andE₁ row.andE₂.andE₁ (eqAt (k := k) hp eq)
  exact transAt hp sum (transAt hp (eqAt hp (matEq_symm (rationalEvaluation_add _ _ _ _ _ _)))
    (transAt hp ev (symmAt hp zw)))

#print axioms rationalEvaluation_twice_product
#print axioms rationalEvaluation_sylvester

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
