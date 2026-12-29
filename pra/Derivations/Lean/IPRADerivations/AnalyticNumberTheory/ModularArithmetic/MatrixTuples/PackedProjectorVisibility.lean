import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationLabel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationVisibility
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalVisibilityExponent

/-! # Visibility of both parts of a field splitting at a normalized row

The common clearing exponent covers a detecting block on each
side. The evaluated complement agrees with the difference from
the scaled identity at the precision of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 1090000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_id isBlockAlgMat_sub)
open RationalBlockTriangular (zeroMat)
open RationalDetectingBlock (splitCost clear_both)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero)
open RationalMatrixValuation
open RationalSignedInteger (natCode)
open RationalSlicedFrame (remainder)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation evaluation_visible)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k e s E u h L m P : PTm n}

theorem visible_split (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (prec : Γ ⊢[PRAAx] le (e+(e+k)) s)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (proper : Γ ⊢[PRAAx] neg (matEq P (identityMat (m*h)) (m*h) (m*h)))
    (he : Γ ⊢[PRAAx] le (splitCost p P m h) e) :
    let A := scaledEvaluation p e m h u L P
    Γ ⊢[PRAAx] neg (bound p A m m (ZT.ofNat (e+(e+k)))) ⋏
      neg (modAt p (e+(e+k)) A (scaleMat (natCode (pw p e)) (identityMat m) m m) m m) := by
  have both := clear_both hp he
  refine .andI (evaluation_visible hp hk prec field row mem live both.andE₁.andE₁ both.andE₁.andE₂) ?_
  have mq := isBlockAlgMat_sub (isBlockAlgMat_id E u m h field.andE₁.andE₁) mem
  have nq : Γ ⊢[PRAAx] neg (matEq (complement P (m*h)) (zeroMat (m*h) (m*h)) (m*h) (m*h)) :=
    .impI (proper.wk.impE (matEq_symm (matEq_of_matSub_zero Prf.hyp0)))
  have vis := evaluation_visible hp hk prec field row mq nq both.andE₂.andE₁ both.andE₂.andE₂
  let Z := scaleMat (natCode (pw p e)) P (m*h) (m*h)
  have rem := lowerAt prec (rationalEvaluation_remainder (pw p e) m Z hp row)
  have eq : Γ ⊢[PRAAx] matEq (scaledEvaluation p e m h u L (complement P (m*h)))
      (rationalEvaluation m h u L (remainder (pw p e) Z (m*h))) m m := by
    unfold scaledEvaluation rationalEvaluation remainder complement Z
    ipra_mat_expr
  exact .impI (vis.wk.impE (of_equal hp.wk eq.wk (from_difference hp.wk rem.wk (symmAt hp.wk Prf.hyp0))))

#print axioms visible_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
