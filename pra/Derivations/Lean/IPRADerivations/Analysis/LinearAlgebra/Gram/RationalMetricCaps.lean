import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpectralAndTraceBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns
import IPRADerivations.Core.InductTactics

/-! # Hadamard's inequality for independent columns with a common squared length bound -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalArgmin (rationalLE subst_rationalLE reflexive transitive rationalLE_congr)
open RationalDivision (rationalEq_symm)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric)
open RationalOrthogonalBasis (metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteEquivalence (posSemiDef posSemiDef_of_positivePivots subst_posSemiDef)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq_left rationalLE_mul_nonneg)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power power_succ power_zero)
open RationalSpectralAndTraceBounds (diagProd subst_diagProd diagProd_succ diagProd_zero
  posSemiDef_diag_nonneg hadamard_det_le_diag_prod)
open RationalSymmetricFactorization (symmetric positivePivots)
open private diagProd_nonneg from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpectralAndTraceBounds

variable {n : ℕ} {Γ : List (Fm PTm n)} {G V m r a : PTm n}

theorem diagonal_product (k : PTm n) (ps : Γ ⊢[PRAAx] posSemiDef (metricGram G V m r) r)
    (cap : Γ ⊢[PRAAx] columnCap G V m r a) :
    Γ ⊢[PRAAx] le k r ⟶ rationalLE (diagProd (metricGram G V m r) k) (power a k) := by
  ipra_induct k using [subst_rationalLE,subst_diagProd,subst_metricGram,subst_power]
  · exact .impI (rationalLE_congr (diagProd_zero _).eqSymm (power_zero _).eqSymm (reflexive _))
  · refine .impI ?_
    ipra_step [ih,hj] with [ps,cap] using
      [subst_posSemiDef,subst_metricGram,subst_columnCap,subst_rationalLE,subst_diagProd,subst_power]
    ipra_scope j sh Δ shifting [G,V,m,r]
    have bound := rationalLE_of_rationalEq_left
      (rationalEq_symm (metricGram_diag_eq_quadForm G' V' m' r' j hj)) (column_cap_at cap hj)
    exact rationalLE_congr (diagProd_succ _ j).eqSymm (power_succ _ j).eqSymm
      (rationalLE_mul_nonneg (diagProd_nonneg _ j r' (le_of_lt hj) ps)
        (posSemiDef_diag_nonneg ps hj) (ih.impE (le_of_lt hj)) bound)

theorem gram_of_cap (sg : Γ ⊢[PRAAx] symmetric G m)
    (pv : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (cap : Γ ⊢[PRAAx] columnCap G V m r a) :
    Γ ⊢[PRAAx] rationalLE (determinant (metricGram G V m r) r) (power a r) := by
  have sm := metricGram_symmetric G V m r sg
  have ps := posSemiDef_of_positivePivots _ _ sm pv
  exact transitive (hadamard_det_le_diag_prod _ _ sm pv) ((diagonal_product r ps cap).impE (le_refl r))

#print axioms diagonal_product
#print axioms gram_of_cap

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
