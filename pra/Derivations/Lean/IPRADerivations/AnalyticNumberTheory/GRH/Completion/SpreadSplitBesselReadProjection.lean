import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselErrorProjection

/-! Read the convolution at an included row. Each term is
a coefficient times the selector of the product address.
Coincident addresses are counted with their coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalConjugation (point_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SpreadRestriction (select subst_select select_at inclusion subst_inclusion orthonormal)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (same subst_same read post pre chain flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadIsometryPairing (identity_of_same)
open SpreadClassPairing (combination combination_at subst_combination)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalFiberVandermonde (subst_delta)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projection_row (f loc : PTm 2) (G P B u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt (inst2 loc i u) B) :
    Γ ⊢[PRAAx] coincide (errorProjection f G P B u)
      (rightMap (weights firstRow G P) (select (address f loc) G B (pairT i u)) one G B)
      B (inst2 loc i u) := by
  unfold coincide errorProjection
  ipra_enter [hj] with [hi] using [subst_combination,subst_rightMap,subst_weights,subst_select]
  refine (combination_at _ _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ (le_refl one) hj).eqSymm)
  unfold SpreadGramError.inner scalarDot
  ipra_qsum_congr [hg] with [hi,hj] using [subst_scalarData,subst_weights,subst_select]
  exact (combo_at _ _ _ _ _ _ _).eqTrans
    ((qmul_congr (weights_at _ _ _ _ hg).eqSymm (read_operator f loc _ _ _ _ _ _ hg hi hj)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms projection_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
