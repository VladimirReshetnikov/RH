import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressionEnergy

/-! # Comparing squared operator norms in three metrics

The middle metric cancels when two maps are composed. An
upper bound for either squared norm can be substituted before
the product is formed. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalOperatorBound

open_ipra

open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_congr_matEq metricGram_right_factor)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalLoewnerAndFischer (loewnerLe_metricGram loewnerLe_trans
  loewnerLe_congr_matEq loewnerLe_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrderLaws (rationalLE_of_rationalEq)
open RationalPositiveDefiniteEquivalence (loewnerLe posSemiDef subst_posSemiDef posSemiDef_at
  quadForm_scaleMat)
open RationalPositiveDefiniteInverse (subst_quadForm)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H K A B F m s k a b : PTm n}

theorem scale_mono (ps : Γ ⊢[PRAAx] posSemiDef H s) (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] loewnerLe (scaleMat a H s s) (scaleMat b H s s) s := by
  unfold loewnerLe
  ipra_enter with [ps,h] using [subst_posSemiDef,subst_quadForm,subst_scaleMat,subst_rationalLE]
  exact rationalLE_of_rationalEq (rationalEq_symm (quadForm_scaleMat _ _ _ _))
    (rationalEq_symm (quadForm_scaleMat _ _ _ _))
    (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero (posSemiDef_at ps)) h)

theorem factor (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (left : Γ ⊢[PRAAx] loewnerLe (metricGram G A m s) (scaleMat a H s s) s)
    (right : Γ ⊢[PRAAx] loewnerLe (metricGram H B s k) K k)
    (eq : Γ ⊢[PRAAx] matEq F (matMul A B m s k) m k) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G F m k) (scaleMat a K k k) k := by
  have pull := matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) eq)
    (metricGram_right_factor G A B m s k)
  have up := loewnerLe_congr_matEq (matEq_symm pull) (metricGram_scale_metric a H B s k)
    (loewnerLe_metricGram _ _ _ _ _ left)
  exact loewnerLe_trans up (loewnerLe_scaleMat _ _ _ _ ha right)

theorem compose (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (left : Γ ⊢[PRAAx] loewnerLe (metricGram G A m s) (scaleMat a H s s) s)
    (right : Γ ⊢[PRAAx] loewnerLe (metricGram H B s k) (scaleMat b K k k) k) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (matMul A B m s k) m k)
      (scaleMat (multiply a b) K k k) k :=
  loewnerLe_congr_matEq (matEq_refl _ _ _) (scaleMat_scaleMat _ _ _ _ _)
    (factor ha left right (matEq_refl _ _ _))

#print axioms scale_mono
#print axioms factor
#print axioms compose

end LeanProofs.IPRA.Analysis.RationalOperatorBound
