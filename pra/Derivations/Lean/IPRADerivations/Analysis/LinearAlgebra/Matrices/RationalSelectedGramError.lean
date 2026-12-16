import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraLiftExchange

/-! # A Gram error test for selecting independent columns

The source dimension minus the squared error of the scaled Gram
operator is a lower bound for the number accepted. This also applies
when the source columns have relations, including zero columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE transitive)
open RationalDivision (subtract rationalEq_of_eq rationalEq_refl)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
open RationalMetricTraceInequalities
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalBlockAlgebraLiftExchange (quadEnvelope_trace_le_projector_global
  quadEnvelope_trace_eq_gram_error_general selfAdjoint_mul_adjoint_right)
open private le_of_natCode_le from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramScore (W B s m k : PTm n) :=
  let E := matSub (scaleMat s (matMul B W k m k) k k) (identityMat k) k k
  subtract (natCode k) (matTrace (matMul E E k k k) k)

theorem gram_score_le_rank (G W B s m k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (sa : Γ ⊢[PRAAx] selfAdjoint G (matMul W B m k m) m) :
    Γ ⊢[PRAAx] rationalLE (gramScore W B s m k) (natCode (selectedRank G W m k)) := by
  let P := selectedProjector G W m k
  let D := scaleMat s (matMul W B m k m) m m
  have pr := selected_projector G W m k sym piv
  have fix : Γ ⊢[PRAAx] matEq (matMul P D m m m) D m m :=
    matEq_trans (scaleMat_mul_left s P (matMul W B m k m) m m m)
      (scaleMat_congr_matEq (rationalEq_refl s) (fixes_product B pr.andE₂.andE₂))
  exact rationalLE_of_rationalEq (quadEnvelope_trace_eq_gram_error_general W B s m k)
    (rationalEq_of_eq pr.andE₂.andE₁)
    (quadEnvelope_trace_le_projector_global G P D m sym piv pr.andE₁ (selfAdjoint_scale sa) fix)

def gramTest (G L W s m k u : PTm n) : Fm PTm n :=
  symmetric L k ⋏ nonzero (determinant L k) ⋏
    rationalLE (natCode u) (gramScore W (rectMetricAdjoint G L W m k) s m k)

theorem rank_of_gram_error (G L W s m k u : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (test : Γ ⊢[PRAAx] gramTest G L W s m k u) :
    Γ ⊢[PRAAx] le u (selectedRank G W m k) :=
  le_of_natCode_le (transitive test.andE₂.andE₂
    (gram_score_le_rank G W _ s m k sym piv
      (selfAdjoint_mul_adjoint_right G L W m k sym test.andE₁ test.andE₂.andE₁)))

#print axioms gram_score_le_rank
#print axioms rank_of_gram_error

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
