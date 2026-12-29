import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneLabel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluatedAffine

/-! # Evaluation of a label between complementary summands

A rational label X acts on each coordinate through X ⊗ I. This action
passes exactly through the section. The row normalization evaluates
the scaled identity, and the quotient product law then evaluates
A (X ⊗ I) (aI − A) at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matKron isBlockAlgMat_matMul)
open RationalKroneckerProduct (matKron integralRect_matKron)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt balanceAt congrAt leftAt rightAt scaleAt symmAt transAt)
open RationalSlicedFrame (remainder sandwich integral_remainder)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation readRow inject readRow_inject tensor_product)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L m A X : PTm n}

private theorem tensor_section (F m h u X : PTm n) :
    let t := m*h
    let Q := matKron X (identityMat h) m m h h
    let J := inject m h u
    Γ ⊢[PRAAx] matEq (matMul (matMul F Q m t t) J m t m)
      (matMul (matMul F J m t m) X m m m) m m := by
  intro t Q J
  exact ipra_chain matEq_trans [
    matMul_assoc F Q J m t t m,
    matMul_congr_right F m t m (tensor_product X m m h u),
    matEq_symm (matMul_assoc F J X m t m m)]

/-- Right multiplication by X ⊗ I passes through evaluation over the rationals. -/
theorem rationalEvaluation_tensor_right (m h u L A X : PTm n) :
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L
      (matMul A (matKron X (identityMat h) m m h h) (m*h) (m*h) (m*h)))
      (matMul (rationalEvaluation m h u L A) X m m m) m m := by
  let Q := matKron X (identityMat h) m m h h
  let t := m*h
  exact matEq_trans (matMul_congr_left (inject m h u) m t m
    (matEq_symm (matMul_assoc (readRow m h L) A Q m t t t)))
    (tensor_section (matMul (readRow m h L) A m t t) m h u X)

theorem rationalEvaluation_tensor (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L) (ix : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] modAt p k
      (rationalEvaluation m h u L (matKron X (identityMat h) m m h h)) X m m :=
  congrAt hp (rightAt hp (readRow_inject m hp row.andE₂.andE₂.andE₁) ix)
    (tensor_section (readRow m h L) m h u X) (matMul_id_left X m m)

theorem rationalEvaluation_remainder (a m A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L) :
    Γ ⊢[PRAAx] modAt p k (rationalEvaluation m h u L (remainder a A (m*h)))
      (remainder a (rationalEvaluation m h u L A) m) m m := by
  refine balanceAt hp ?_ (scaleAt a hp (readRow_inject m hp row.andE₂.andE₂.andE₁))
  unfold remainder rationalEvaluation
  ipra_mat_expr

theorem rationalEvaluation_sandwich (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] modAt p k
      (rationalEvaluation m h u L (sandwich a A (matKron X (identityMat h) m m h h) (m*h)))
      (sandwich a (rationalEvaluation m h u L A) X m) m m := by
  have iq := integralRect_matKron _ _ _ _ _ _ _ hp ix (integralRect_identityMat p h hp)
  have hq := isBlockAlgMat_matKron X _ E u m m h (inRegAlg_id E u h alg.andE₁)
  have prod := rationalEvaluation_mul hp hk alg row (integralRect_matMul _ _ _ _ _ _ hp ia iq)
    (integral_remainder a hp ia) (isBlockAlgMat_matMul alg.andE₁ ha hq)
  have ev := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  have rem := leftAt hp (integralRect_matMul _ _ _ _ _ _ hp ev ix)
    (rationalEvaluation_remainder a m A hp row)
  exact transAt hp (symmAt hp prod) (congrAt hp rem
    (matMul_congr_left _ _ _ _ (rationalEvaluation_tensor_right m h u L A X)) (matEq_refl _ _ _))

#print axioms rationalEvaluation_tensor_right
#print axioms rationalEvaluation_tensor
#print axioms rationalEvaluation_remainder
#print axioms rationalEvaluation_sandwich

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
