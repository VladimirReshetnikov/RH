import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # A rational isometric factor from a square Gram factor

If A and a square matrix T have the same positive Gram matrix,
then A = V T with Vᵀ V = I. A symmetric matrix fixing A and
factoring through A must therefore be V Vᵀ. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalIsometricFactor

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalIdentityMetric (sym)
open RationalIndependentColumns (metricLeft subst_metricLeft metric_left
  right_of_equal_width fixes_right_mul)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor metricGram_id_basis)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (positivePivots_congr_matEq)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K A T V C m r : PTm n}

def isometry (A T m r : PTm n) := matMul A (metricLeft (identityMat r) T r r) m r r

ipra_subst isometry [subst_matMul,subst_metricLeft,subst_identityMat]

theorem factor_of_equal_grams
    (hp : Γ ⊢[PRAAx] positivePivots (metricGram (identityMat m) A m r) r)
    (e : Γ ⊢[PRAAx] matEq (metricGram (identityMat m) A m r) (metricGram (identityMat r) T r r) r r) :
    let V := isometry A T m r
    Γ ⊢[PRAAx] matEq (matMul (transpose V m r) V r m r) (identityMat r) r r ⋏
      matEq (matMul V T m r r) A m r := by
  let L := metricLeft (identityMat r) T r r
  have lt := metric_left _ _ _ _ (sym r) (positivePivots_congr_matEq e hp)
  have tl := right_of_equal_width (.eqRefl r) lt
  refine .andI ?_ (matEq_trans (matMul_assoc A L T m r r r)
    (matEq_trans (matMul_congr_right A m r r lt) (matMul_id_right A m r)))
  have gram := matEq_trans (metricGram_right_factor (identityMat m) A L m r r)
    (matEq_trans (metricGram_congr_matEq e (matEq_refl L r r))
      (matEq_symm (metricGram_right_factor (identityMat r) T L r r r)))
  refine matEq_trans (matEq_symm (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _))) ?_
  exact matEq_trans gram (matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) tl)
    (metricGram_id_basis _ _))

theorem range_of_factor (hs : Γ ⊢[PRAAx] symmetric K m)
    (fix : Γ ⊢[PRAAx] matEq (matMul K V m m r) V m r)
    (fac : Γ ⊢[PRAAx] matEq (matMul V C m r m) K m m)
    (iso : Γ ⊢[PRAAx] matEq (matMul (transpose V m r) V r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (matMul V (transpose V m r) m r m) K m m := by
  have fixed := matEq_trans (matEq_symm (matMul_congr_right (transpose V m r) r m m
      (symmetric_to_matEq_transpose hs)))
    (matEq_trans (matEq_symm (transpose_matMul K V m m r)) (transpose_congr_matEq fix))
  have coords := matEq_trans (matEq_symm fixed)
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm fac))
      (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
        (matEq_trans (matMul_congr_left _ _ _ _ iso) (matMul_id_left _ _ _))))
  exact matEq_trans (matMul_congr_right V m r m coords) fac

theorem isometry_of_gram
    (hs : Γ ⊢[PRAAx] symmetric K m)
    (fix : Γ ⊢[PRAAx] matEq (matMul K A m m r) A m r)
    (fac : Γ ⊢[PRAAx] matEq (matMul A C m r m) K m m)
    (hp : Γ ⊢[PRAAx] positivePivots (metricGram (identityMat m) A m r) r)
    (e : Γ ⊢[PRAAx] matEq (metricGram (identityMat m) A m r) (metricGram (identityMat r) T r r) r r) :
    let V := isometry A T m r
    Γ ⊢[PRAAx] matEq (matMul (transpose V m r) V r m r) (identityMat r) r r ⋏
      matEq (matMul V (transpose V m r) m r m) K m m := by
  have h := factor_of_equal_grams hp e
  have range := matEq_trans (matEq_symm (matMul_assoc (isometry A T m r) T C m r r m))
    (matEq_trans (matMul_congr_left C m r m h.andE₂) fac)
  exact .andI h.andE₁ (range_of_factor hs (fixes_right_mul _ _ fix) range h.andE₁)

#print axioms isometry_of_gram

end LeanProofs.IPRA.Analysis.RationalIsometricFactor
