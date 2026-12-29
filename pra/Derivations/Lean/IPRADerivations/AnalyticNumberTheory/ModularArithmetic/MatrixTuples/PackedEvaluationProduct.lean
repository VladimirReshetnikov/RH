import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRegularReader

/-! # Multiplication after evaluation at a normalized row

The left factor acts on the quotient defined by the row. This suffices
to pass a product through evaluation, even when the right factor is an
arbitrary integral matrix of the same size. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (matMul integralRect integralRect_matMul)
open RationalMatrixValuation (modAt)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation readRow_integral inject_integral)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q m t H J Z : PTm n}
  {p k E u h L A B : PTm n}

theorem compression_mul (B : PTm n) (hq : Γ ⊢[PRAAx] le two Q)
    (hh : Γ ⊢[PRAAx] lt H (size Q m t))
    (sect : Γ ⊢[PRAAx] mul Q m t m H J ≐ unit Q m)
    (stable : Γ ⊢[PRAAx] quotientStable Q m t H J Z) :
    Γ ⊢[PRAAx] mul Q m m m (compression Q m t H Z J) (compression Q m t H B J) ≐
      compression Q m t H (mul Q t t t Z B) J := by
  have h := le_trans Common.one_le_two hq
  have act := compression_action hq hh sect stable
  have eq : Γ ⊢[PRAAx] mul Q m m t (compression Q m t H Z J) (mul Q m t t H B) ≐
      mul Q m t t H (mul Q t t t Z B) :=
    ipra_chain [← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ act (.eqRefl _),
      mul_assoc _ _ _ _ _ _ _ h]
  exact ipra_chain [← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ eq (.eqRefl _)]

theorem evaluated_mul (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h))
    (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) :
    Γ ⊢[PRAAx] mul (pw p k) m m m (evaluated p k m h u L A) (evaluated p k m h u L B) ≐
      evaluated p k m h u L (matMul A B (m*h) (m*h) (m*h)) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have prod := compression_mul (localPack p k (m*h) (m*h) B) hq (localPack_lt _ _ _ _ hp)
    (evaluation_section m hp hk row) (evaluation_stable hp alg row ia mem)
  have eq := localPack_mul k hp ia ib
  exact ipra_chain [mul_eq _ _ _ _ (evaluated_eq hp row ia) (evaluated_eq hp row ib),prod,
    mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) eq.eqSymm) (.eqRefl _),
    ← evaluated_eq hp row (integralRect_matMul _ _ _ _ _ _ hp ia ib)]

theorem integral_rationalEvaluation (hp : Γ ⊢[PRAAx] prime p)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) (il : Γ ⊢[PRAAx] integralRect p L one h)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) :
    Γ ⊢[PRAAx] integralRect p (rationalEvaluation m h u L A) m m :=
  integralRect_matMul _ _ _ _ _ _ hp
    (integralRect_matMul _ _ _ _ _ _ hp (readRow_integral m hp il) ia) (inject_integral m hp iu)

theorem rationalEvaluation_mul (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h))
    (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) :
    Γ ⊢[PRAAx] modAt p k (matMul (rationalEvaluation m h u L A)
      (rationalEvaluation m h u L B) m m m)
      (rationalEvaluation m h u L (matMul A B (m*h) (m*h) (m*h))) m m := by
  have a := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  have b := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ib
  have ab := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁
    (integralRect_matMul _ _ _ _ _ _ hp ia ib)
  exact modAt_of_localPack_eq hp (integralRect_matMul _ _ _ _ _ _ hp a b) ab
    ((localPack_mul k hp a b).eqTrans (evaluated_mul hp hk alg row ia ib mem))

#print axioms compression_mul
#print axioms evaluated_mul
#print axioms integral_rationalEvaluation
#print axioms rationalEvaluation_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
