import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalCompression
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse

/-! # A local reading of an invertible matrix passes the unit test

An integral right inverse on the original space gives a right
inverse at the chosen row modulo the prime. Reversing this identity
on square matrices supplies the left inverse sought by frameTest. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt eqAt transAt lowerAt)
open RationalSplitColumn (rationalEvaluation unitBasisEigenrow inject readRow readRow_inject)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m E u h R A B : PTm n}

theorem frameTest_of_section (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (e : Γ ⊢[PRAAx] modAt p one (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m A) ≐ one := by
  have q := le_trans hp.andE₁ (le_base_pw (le_refl one))
  have lo := localPack_lt one m m B hp
  have inv := localPack_section hp (le_refl one) ia ib e
  have hit := frameTest_of lo (reverse_inverse q lo inv)
  ipra_rw [pw_one p] at hit using [subst_frameTest]
  exact hit

theorem frameTest_of_evaluated_section (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h R)
    (ia : Γ ⊢[PRAAx] integralRect p A (m*h) (m*h)) (ib : Γ ⊢[PRAAx] integralRect p B (m*h) (m*h))
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B (m*h) (m*h) (m*h)) (identityMat (m*h)) (m*h) (m*h)) :
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (rationalEvaluation m h u R A)) ≐ one := by
  have left := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ia
  have right := integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ib
  have prod := rationalEvaluation_mul hp hk alg row ia ib mem
  have unit := matEq_trans (rationalEvaluation_congr m h u R ab)
    (matMul_congr_left (inject m h u) m (m*h) m (matMul_id_right (readRow m h R) m (m*h)))
  exact frameTest_of_section hp left right (lowerAt hk (transAt hp prod
    (transAt hp (eqAt hp unit) (readRow_inject m hp row.andE₂.andE₂.andE₁))))

#print axioms frameTest_of_section
#print axioms frameTest_of_evaluated_section

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
