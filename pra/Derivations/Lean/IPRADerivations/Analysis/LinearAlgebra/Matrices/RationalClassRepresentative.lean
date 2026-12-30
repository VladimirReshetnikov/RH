import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # A single representative in a weighted class

A column placed at class j and multiplied by the stabilizer
order has the same pairing as the original column evaluated at
that representative. Its squared length costs just one copy of
the order, since one copy cancels against the class weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalClassMetric (blocks)
open RationalDivision (positive_nonzero rationalEq_refl)
open RationalGramPullback (metricGram_right_factor metricGram_congr_matEq)
open RationalLiftChainExchange (metricGram_scale_basis metricGram_scale_metric)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_right
  scaleMat_scaleMat scaleMat_reciprocal scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (metricGram transpose_scaleMat)
open RationalRepresentationOrder (positive_natCode_of_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o : PTm 2} {s j z : PTm n}

def classMap (o : PTm 2) (B j s m b z : PTm n) :=
  scaleMat (natCode (inst2 o j z)) (matMul (inject s m j) B (s*m) m b) (s*m) b

theorem classMap_evaluation (G B V m b k : PTm n) (hj : Γ ⊢[PRAAx] lt j s)
    (hq : Γ ⊢[PRAAx] le one (inst2 o j z)) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (classMap o B j s m b z) (s*m) b)
        (matMul (blocks o G s m z) V (s*m) (s*m) k) b (s*m) k)
      (matMul (matMul (transpose B m b) G b m m) (matMul (read s m j) V m (s*m) k) b m k) b k :=
  ipra_chain matEq_trans [matMul_congr_left _ _ _ _ (transpose_scaleMat _ _ _ _),
    scaleMat_mul_right _ _ _ _ _ _,scaleMat_reciprocal (positive_nonzero (positive_natCode_of_pos hq))
      (deposit_evaluation o G B V m b k z hj)]

theorem classMap_gram (G B m b : PTm n) (hj : Γ ⊢[PRAAx] lt j s)
    (hq : Γ ⊢[PRAAx] le one (inst2 o j z)) :
    Γ ⊢[PRAAx] matEq (metricGram (blocks o G s m z) (classMap o B j s m b z) (s*m) b)
      (scaleMat (natCode (inst2 o j z)) (metricGram G B m b) b b) b b := by
  let q := natCode (inst2 o j z)
  have inner := matEq_trans (metricGram_right_factor (Γ := Γ)
    (blocks o G s m z) (inject s m j) B (s*m) m b)
    (matEq_trans (metricGram_congr_matEq (class_gram o G m z hj) (matEq_refl _ _ _))
      (metricGram_scale_metric _ _ _ _ _))
  have cancel := scaleMat_reciprocal (positive_nonzero (positive_natCode_of_pos hq)) inner
  exact ipra_chain matEq_trans with matEq_symm [metricGram_scale_basis _ q _ _ _,
    ← scaleMat_scaleMat q q _ _ _,scaleMat_congr_matEq (rationalEq_refl q) cancel]

#print axioms classMap_evaluation
#print axioms classMap_gram

end LeanProofs.IPRA.Analysis.RationalTensorColumn
