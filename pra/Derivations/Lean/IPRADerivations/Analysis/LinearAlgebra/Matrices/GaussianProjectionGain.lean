import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionOnto
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianUnitaryGain

/-! # Orthogonal projection of a Gaussian operator

The Gram matrix of the discarded component is positive semidefinite.
Thus projecting the output onto any column span preserves the original
upper bound for squared gain. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalLoewnerAndFischer (loewnerLe_add_of_posSemiDef loewnerLe_congr_matEq loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_pythagoras)
open RationalMetricTraceInequalities (orthProjector)
open RationalPositiveDefiniteEquivalence (loewnerLe posSemiDef posSemiDef_metricGram
  posSemiDef_of_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P G A B k m s R : PTm n}

theorem RationalMetricTraceInequalities.metricGram_left_projection_le (A m : PTm n)
    (hg : Γ ⊢[PRAAx] posSemiDef G k) (hp : Γ ⊢[PRAAx] orthProjector G P k) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (matMul P A k k m) k m) (metricGram G A k m) m :=
  loewnerLe_congr_matEq (matEq_refl _ _ _) (matEq_symm (metricGram_pythagoras G P A k m hp))
    (loewnerLe_add_of_posSemiDef _ (posSemiDef_metricGram _ _ _ _ hg))

namespace GaussianMatrixEnergy

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (same subst_same read)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing (orthogonal of_onto)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorSize (onto)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianProduct (project_at subst_project)
open RationalGramPullback (metricGram_congr_matEq)
open RationalIdentityMetric (sym pivots)
open RationalMetricTraceInequalities (metricGram_left_projection_le)

theorem realified_of_same (h : Γ ⊢[PRAAx] same A B k m) :
    Γ ⊢[PRAAx] matEq (realified A k m) (realified B k m) (k*two) (m*two) := by
  apply realified_of_parts
  unfold parts columnParts
  ipra_enter [hj,hi] with [h] using [subst_same,subst_rationalEq,subst_cell,subst_fstT,subst_sndT,
    subst_project,subst_imaginary]
  have e := (read h hi hj).eqSymm
  exact .andI (rationalEq_of_eq ((project_at _ hi hj).eqTrans (congrFst e)))
    (rationalEq_of_eq ((imaginary_at _ hi hj).eqTrans (congrSnd e)))

theorem realified_orthogonal (hp : Γ ⊢[PRAAx] orthogonal P k) :
    Γ ⊢[PRAAx] orthProjector (identityMat (k*two)) (realified P k k) (k*two) := by
  have t := matEq_trans (transpose_realified P k k) (realified_of_same hp.andE₁)
  exact .andI (matEq_trans (realified_product P P k k k) (realified_of_same hp.andE₂))
    (matEq_trans (matMul_id_left _ _ _) (matEq_symm (matEq_trans (matMul_id_right _ _ _) t)))

theorem squaredGain_left_projection (hp : Γ ⊢[PRAAx] orthogonal P k)
    (h : Γ ⊢[PRAAx] squaredGain A k m R) :
    Γ ⊢[PRAAx] squaredGain (rightMap P A k k m) k m R :=
  loewnerLe_trans (loewnerLe_congr_matEq
    (metricGram_congr_matEq (matEq_refl _ _ _) (realified_product P A k k m))
    (matEq_refl _ _ _) (metricGram_left_projection_le _ _
      (posSemiDef_of_positivePivots _ _ (sym _) (pivots _)) (realified_orthogonal hp))) h

theorem squaredGain_left_onto (hb : Γ ⊢[PRAAx] shape B k s)
    (h : Γ ⊢[PRAAx] squaredGain A k m R) :
    Γ ⊢[PRAAx] squaredGain (rightMap (onto B k s) A k k m) k m R :=
  squaredGain_left_projection (of_onto _ _ _ hb) h

#print axioms metricGram_left_projection_le
#print axioms realified_of_same
#print axioms realified_orthogonal
#print axioms squaredGain_left_projection
#print axioms squaredGain_left_onto

end GaussianMatrixEnergy
end LeanProofs.IPRA.Analysis
