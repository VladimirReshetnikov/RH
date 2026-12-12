import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselDual

/-! Take the adjoint of a weighted operator by switching
the row of weights to the corresponding column and replacing
each summand by its adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (chain pre post assoc flip reverse_product star)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalConjugation (point_mul)
open SpreadGramError (real_natural)
open SpreadRamifiedBudget (accuracy)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalPermutationSum (contract subst_contract range_at)
open SpreadGramError (mixedTerm)
open SpreadOrthogonalProjector (product_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjoint_sum (D : PTm 2) (G P M y : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] same (adjoint (combination firstRow D G M P y) M M)
      (combination firstColumn (stars D) G M P (pairT M y)) M M := by
  unfold orthogonal at hp
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hp,hG] using [subst_same,subst_adjoint,subst_combination,subst_rightMap]
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (combination_at _ _ _ _ _ _ _ _ hj hi)).eqTrans
    (Prf.eqTrans ?_ (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm))
  unfold SpreadGramError.inner
  refine (point_sum _ _ _).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hg] with [hp,hG,hi,hj] using [subst_same,subst_adjoint,subst_rightMap]
  rw [point_body_at]
  have c := (coeff_value hp hG hg).eqTrans (column_at _ _).eqSymm
  refine (point_congr (combo_at _ _ _ _ _ _ _)).eqTrans
    ((point_mul _ _).eqTrans (Prf.eqTrans ?_ (combo_at _ _ _ _ _ _ _).eqSymm))
  exact qmul_congr (point_congr c) (stars_cell D _ _ _ _ _ hi hj).eqSymm

#print axioms adjoint_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
