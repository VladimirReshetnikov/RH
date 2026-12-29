import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluatedIntertwiners
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeSplitting

/-! # Two exact arithmetic maps give a local pair at finite precision

Use a common polynomial code t at the two ends. Naturality of
the splitting then supplies both projector comparisons. Only the
forward intertwining law for the original actions is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2040000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_scale)
open RationalEntryExpansion (cleared)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode)
open RationalSlicedFrame (arrowPair clearPower clearPower_product reverse_intertwining)
open RationalSplitColumn (unitBasisEigenrow)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e k s l E u h t m L S T A P K J V W : PTm n}

open RationalBlockKrylov (split_intertwine)
open RationalPrimeSplitting (resolved summand)

theorem scaledEvaluation_inverse (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (iS : Γ ⊢[PRAAx] cleared p a S (m*h) (m*h))
    (it : Γ ⊢[PRAAx] cleared p a T (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h S)
    (st : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul S T b b b) (identityMat b) b b) :
    let X := scaledEvaluation p a m h u L S
    let Y := scaledEvaluation p a m h u L T
    Γ ⊢[PRAAx] modAt p s (matMul X Y m m m) (scalarMat (natCode (pw p a * pw p a)) m) m m :=
  rationalEvaluation_scalar_product hp hs alg row iS it (isBlockAlgMat_scale _ mem)
    (clearPower_product p a st)

theorem evaluation_arrowPair (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (prec : Γ ⊢[PRAAx] le (l+(e+(e+k))) s)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (hj : Γ ⊢[PRAAx] isBlockAlgMat E u m m h J)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (out' : Γ ⊢[PRAAx] resolved E u J m h t)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h S)
    (inv : Γ ⊢[PRAAx] isBlockAlgMat E u m m h T)
    (iS : Γ ⊢[PRAAx] cleared p a S (m*h) (m*h))
    (it : Γ ⊢[PRAAx] cleared p a T (m*h) (m*h))
    (ia : Γ ⊢[PRAAx] cleared p e (summand K m h t) (m*h) (m*h))
    (ip : Γ ⊢[PRAAx] cleared p e (summand J m h t) (m*h) (m*h))
    (ik : Γ ⊢[PRAAx] cleared p l K (m*h) (m*h))
    (ij : Γ ⊢[PRAAx] cleared p l J (m*h) (m*h))
    (st : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul S T b b b) (identityMat b) b b)
    (ts : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul T S b b b) (identityMat b) b b)
    (act : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul K S b b b) (matMul S J b b b) b b)
    (left : Γ ⊢[PRAAx] modAt p s (scaledEvaluation p l m h u L K) (clearPower p l V m) m m)
    (right : Γ ⊢[PRAAx] modAt p s (scaledEvaluation p l m h u L J) (clearPower p l W m) m m) :
    let X := scaledEvaluation p a m h u L S
    let Y := scaledEvaluation p a m h u L T
    let A := scaledEvaluation p e m h u L (summand K m h t)
    let P := scaledEvaluation p e m h u L (summand J m h t)
    Γ ⊢[PRAAx] arrowPair p a e k m A P V W X Y := by
  have lo := le_trans (le_add_left _ l) prec
  have back := reverse_intertwining st ts act
  have f := matEq_symm (split_intertwine alg out.andE₁ mem (matEq_symm act))
  have g := matEq_symm (split_intertwine alg out.andE₁ inv (matEq_symm back))
  exact ipra_and [integral_scaledEvaluation hp row iS,integral_scaledEvaluation hp row it,
    lowerAt lo (scaledEvaluation_inverse hp hs alg row iS it mem st),
    lowerAt lo (scaledEvaluation_inverse hp hs alg row it iS inv ts),
    lowerAt lo (scaledEvaluation_intertwine hp hs alg row ia iS ip out.andE₂.andE₁ mem f),
    lowerAt lo (scaledEvaluation_intertwine hp hs alg row ip it ia out'.andE₂.andE₁ inv g),
    evaluation_action_map hp hs alg row prec ik iS ij hk mem act left right,
    evaluation_action_map hp hs alg row prec ij it ik hj inv back right left]

#print axioms scaledEvaluation_inverse
#print axioms evaluation_arrowPair

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
