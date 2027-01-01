import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleGain

/-! # A scalar majorant for rectangular Gaussian operators

Compare the two scalar multiples of the positive semidefinite Gram
matrix before applying the gain estimate. This avoids a separate sign
hypothesis on the gain bound, even when the input dimension is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matScale subst_matScale)
open GaussianRationalInvertibleNorm (norm_nonnegative)
open GaussianRationalMetric (qnormSq)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply)
open RationalIdentityMetric (sym pivots)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_scaleMat loewnerLe_trans)
open RationalMatrixAlgebra (matEq_symm)
open RationalMatrixScaling (scaleMat_scaleMat)
open RationalMetricTraceInequalities (loewnerLe_scale_mono)
open RationalPositiveDefiniteEquivalence (posSemiDef_metricGram posSemiDef_of_positivePivots)
open RationalRepresentationOrder (rationalLE_zero_of_nonneg_num)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m k R W z T i x y : PTm n} {f g : PTm 2}

theorem squaredGain_matScale_bound (h : Γ ⊢[PRAAx] squaredGain A m k R)
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) T) :
    Γ ⊢[PRAAx] squaredGain (matScale z A m k) m k (multiply T R) := by
  have ht := transitive (rationalLE_zero_of_nonneg_num (norm_nonnegative z)) hz
  refine loewnerLe_congr_matEq (matEq_symm (metricGram_matScale z A m k))
    (scaleMat_scaleMat _ _ _ _ _) (loewnerLe_trans (loewnerLe_scale_mono ?_ hz)
      (loewnerLe_scaleMat _ _ _ _ ht h))
  exact posSemiDef_metricGram _ _ _ _ (posSemiDef_of_positivePivots _ _ (sym _) (pivots _))

/-- Keep the final weight unchanged when scaling the common gain. -/
theorem squaredGain_matScale_weight (h : Γ ⊢[PRAAx] squaredGain A m k (multiply R W))
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) T) :
    Γ ⊢[PRAAx] squaredGain (matScale z A m k) m k (multiply (multiply T R) W) := by
  ipra_rw [multiply_associative T R W] using [subst_squaredGain]
  exact squaredGain_matScale_bound h hz

/-- The matrix and its complex coefficient share the index and have
separate parameters. -/
def scaledBody (f g : PTm 2) : PTm 2 :=
  let xy := fstT (var 1)
  let mk := sndT (var 1)
  matScale (inst2 g (var 0) (fstT xy)) (inst2 f (var 0) (sndT xy)) (fstT mk) (sndT mk)

theorem scaledBody_at (f g : PTm 2) (i x y m k : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledBody f g) i (pairT (pairT x y) (pairT m k)) ≐
      matScale (inst2 g i x) (inst2 f i y) m k := by
  ipra_eval! [scaledBody,subst_matScale,subst_inst2]

theorem squaredGain_scaledBody
    (h : Γ ⊢[PRAAx] squaredGain (inst2 f i y) m k (multiply R W))
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq (inst2 g i x)) T) :
    Γ ⊢[PRAAx] squaredGain (inst2 (scaledBody f g) i (pairT (pairT x y) (pairT m k))) m k
      (multiply (multiply T R) W) := by
  ipra_rw [scaledBody_at f g i x y m k] using [subst_squaredGain]
  exact squaredGain_matScale_weight h hz

#print axioms squaredGain_matScale_bound
#print axioms squaredGain_matScale_weight
#print axioms scaledBody_at
#print axioms squaredGain_scaledBody

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
