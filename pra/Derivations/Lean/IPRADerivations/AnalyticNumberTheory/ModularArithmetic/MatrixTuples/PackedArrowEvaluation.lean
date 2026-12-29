import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximateInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Evaluating inverse and intertwining identities at a normalized row

The section R is the identity modulo p^s. For an integral matrix
representing a scalar c, its evaluation Y equals cR. Multiplying Y
by the integral inverse of R gives an integral representative of cI
without any assumption on the code of c itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat)
open RationalMatrixValuation (modAt transAt symmAt congrAt lowerAt leftAt near_inverse)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation readRow inject readRow_inject)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s E u h L m A P S T c : PTm n}

theorem rationalEvaluation_congr (m h u L : PTm n)
    (eq : Γ ⊢[PRAAx] matEq A P (m*h) (m*h)) :
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L A) (rationalEvaluation m h u L P) m m :=
  matMul_congr_left (inject m h u) m (m*h) m
    (matMul_congr_right (readRow m h L) m (m*h) (m*h) eq)

theorem rationalEvaluation_of_scalar (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h))
    (eq : Γ ⊢[PRAAx] matEq A (scalarMat c (m*h)) (m*h) (m*h)) :
    Γ ⊢[PRAAx] modAt p s (rationalEvaluation m h u L A) (scalarMat c m) m m := by
  let R := matMul (readRow m h L) (inject m h u) m (m*h) m
  let Y := rationalEvaluation m h u L A
  have norm := readRow_inject m hp row.andE₂.andE₂.andE₁
  have inv := near_inverse hp (lowerAt hs norm)
  have iy := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  have fac : Γ ⊢[PRAAx] matEq Y (matMul (scalarMat c m) R m m m) m m := by
    refine matEq_trans (rationalEvaluation_congr m h u L eq) ?_
    unfold rationalEvaluation R
    ipra_mat_expr
  have step := leftAt hp (integralRect_matMul _ _ _ _ _ _ hp iy inv.andE₁) norm
  refine congrAt hp step (matEq_symm (matMul_inverse_pair_right Y m inv.andE₂.andE₂)) ?_
  exact matEq_trans (matMul_id_right _ _ _) (matEq_trans (matMul_congr_left _ _ _ _ fac)
    (matMul_inverse_pair_right (scalarMat c m) m inv.andE₂.andE₁))

theorem rationalEvaluation_scalar_product (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (iS : Γ ⊢[PRAAx] integralRect p S (m*h) (m*h)) (it : Γ ⊢[PRAAx] integralRect p T (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h S)
    (st : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul S T b b b) (scalarMat c b) b b) :
    Γ ⊢[PRAAx] modAt p s (matMul (rationalEvaluation m h u L S) (rationalEvaluation m h u L T) m m m)
      (scalarMat c m) m m :=
  transAt hp (rationalEvaluation_mul hp hs alg row iS it mem)
    (rationalEvaluation_of_scalar hp hs row (integralRect_matMul _ _ _ _ _ _ hp iS it) st)

theorem rationalEvaluation_intertwine (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le one s)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (iS : Γ ⊢[PRAAx] integralRect p S (m*h) (m*h))
    (ip : Γ ⊢[PRAAx] integralRect p P (m*h) (m*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h S)
    (act : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul A S b b b) (matMul S P b b b) b b) :
    let X := rationalEvaluation m h u L S
    Γ ⊢[PRAAx] modAt p s (matMul (rationalEvaluation m h u L A) X m m m)
      (matMul X (rationalEvaluation m h u L P) m m m) m m := by
  have left := rationalEvaluation_mul hp hs alg row ia iS ha
  have right := rationalEvaluation_mul hp hs alg row iS ip mem
  exact transAt hp (congrAt hp left (matEq_refl _ _ _) (rationalEvaluation_congr m h u L act))
    (symmAt hp right)

#print axioms rationalEvaluation_congr
#print axioms rationalEvaluation_of_scalar
#print axioms rationalEvaluation_scalar_product
#print axioms rationalEvaluation_intertwine

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
