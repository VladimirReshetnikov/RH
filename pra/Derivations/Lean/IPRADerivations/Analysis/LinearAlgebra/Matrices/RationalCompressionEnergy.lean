import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingPivots
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricDeterminantBound

/-! # The absolute determinant of a compression from a norm estimate

The energy bound need only hold on the lifted subspace. Orthogonal
projection does not increase that energy. This proves the determinant
estimate even if the compressed operator is singular or is not
self-adjoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (positive rationalEq_symm)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor metricGram_scale_metric)
open RationalLocalInversion (scaleMat)
open RationalLoewnerAndFischer (loewnerLe_metricGram loewnerLe_congr_matEq loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric
  metricProjector subst_metricProjector metricProjector_energy_le)
open RationalMetricPairing (pairing_pivots)
open RationalPositiveDefiniteEquivalence (loewnerLe quadForm_metricGram)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSymmetricFactorization (symmetric subst_symmetric positivePivots subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k x : PTm n}

theorem projector_loewner (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hg : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] loewnerLe (metricGram H (metricProjector H V m k) m m) H m := by
  unfold loewnerLe
  ipra_enter [] with [hs,hp,hg] using [subst_symmetric,subst_positivePivots,subst_nonzero,
    subst_determinant,subst_metricGram,subst_metricProjector]
  exact rationalLE_of_rationalEq_left (rationalEq_symm (quadForm_metricGram _ _ _ _ _))
    (metricProjector_energy_le _ _ _ _ _ hs hp hg)

theorem compression_loewner (U : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hg : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] loewnerLe (metricGram (metricGram H V m k) (compressed H V U m k) k k)
      (metricGram H (matMul U V m m k) m k) k := by
  let W := matMul U V m m k
  have proj := loewnerLe_metricGram _ _ W m k (projector_loewner hs hp hg)
  refine loewnerLe_congr_matEq ?_ (matEq_refl _ _ _) proj
  exact matEq_trans (matEq_symm (metricGram_right_factor _ _ _ _ _ _))
    (matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (matEq_symm (project _ _ _ _ _)))
      (metricGram_right_factor _ _ _ _ _ _))

theorem abs_determinant_le_of_energy
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hg : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (hx : Γ ⊢[PRAAx] positive x)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram H (matMul U V m m k) m k)
      (scaleMat (multiply x x) (metricGram H V m k) k k) k) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant (compressed H V U m k) k)) (power x k) :=
  abs_determinant_le (metricGram_symmetric H V m k hs) (pairing_pivots H V V m k hs hp hg) hx
    (loewnerLe_trans (compression_loewner U hs hp hg) bound)

theorem abs_determinant_le_of_operator
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hg : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (hx : Γ ⊢[PRAAx] positive x)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram H U m m) (scaleMat (multiply x x) H m m) m) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant (compressed H V U m k) k)) (power x k) :=
  abs_determinant_le_of_energy hs hp hg hx
    (loewnerLe_congr_matEq (matEq_symm (metricGram_right_factor _ _ _ _ _ _))
      (metricGram_scale_metric _ _ _ _ _) (loewnerLe_metricGram _ _ _ _ _ bound))

#print axioms projector_loewner
#print axioms compression_loewner
#print axioms abs_determinant_le_of_energy
#print axioms abs_determinant_le_of_operator

end LeanProofs.IPRA.Analysis.RationalLiftCompression
