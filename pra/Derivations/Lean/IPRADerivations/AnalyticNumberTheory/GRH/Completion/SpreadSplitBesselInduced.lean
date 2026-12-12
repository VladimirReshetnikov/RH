import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCorrelation

/-! An operator equal to its own Gram matrix is a self-adjoint
projection. Thus orthogonality of the group-indexed projection
passes to the action on the representation space. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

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
open GaussianRationalFubini (row_entry rowFirst)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem of_gram (L M : PTm n) (h : Γ ⊢[PRAAx] same (gram L M M) L M M) :
    Γ ⊢[PRAAx] orthogonal L M := by
  have hs := chain (flip (star h)) (chain (SpreadMatrixCompression.column_star L M M) h)
  exact .andI hs (chain (post L M (flip hs)) h)

theorem regular_projection (p q inv D : PTm 2) (G P M z y : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] regular p q inv D G P M z y) :
    Γ ⊢[PRAAx] orthogonal (combination firstRow D G M P y) M :=
  of_gram _ _ (regular_gram _ _ _ _ _ _ _ _ _ hp hG h)

#print axioms of_gram
#print axioms regular_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
