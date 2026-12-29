import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerCompression

/-! # Polynomial evaluation at a split place

Reduction of the full field-linear action intertwines with the
smaller matrix through the normalized row. The section then
recovers the polynomial of the smaller matrix to the same
precision. No extra digits are needed for a high degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 20100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (matMul integralRect integralRect_matMul)
open RationalMatrixHorner (scalarHorner coefficientsIntegral scalarHorner_compressAt)
open RationalMatrixValuation (modAt)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation readRow readRow_integral
  inject_integral readRow_inject)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p k E u h L A m d y : PTm n}

theorem rationalEvaluation_action (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) :
    Γ ⊢[PRAAx] modAt p k (matMul (rationalEvaluation m h u L A) (readRow m h L) m m (m*h))
      (matMul (readRow m h L) A m (m*h) (m*h)) m (m*h) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have i := readRow_integral m hp row.andE₂.andE₁
  have j := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  have g := compression_action hq (localPack_lt _ _ _ _ hp)
    (evaluation_section m hp hk row) (evaluation_stable hp alg row ia mem)
  exact modAt_of_localPack_eq hp (integralRect_matMul _ _ _ _ _ _ hp j i)
    (integralRect_matMul _ _ _ _ _ _ hp i ia)
    (ipra_chain [localPack_mul k hp j i,mul_eq _ _ _ _ (evaluated_eq hp row ia) (.eqRefl _),
      g,← localPack_mul k hp i ia])

theorem rationalEvaluation_horner (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) :
    Γ ⊢[PRAAx] modAt p k (scalarHorner F (rationalEvaluation m h u L A) m d y (succ d))
      (rationalEvaluation m h u L (scalarHorner F A (m*h) d y (succ d))) m m :=
  scalarHorner_compressAt hp (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia) ia
    (inject_integral m hp row.andE₁) hf (le_refl _) (readRow_inject m hp row.andE₂.andE₂.andE₁)
    (rationalEvaluation_action hp hk alg row ia mem)

#print axioms rationalEvaluation_action
#print axioms rationalEvaluation_horner

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
