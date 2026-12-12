import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeComparison

/-! A permutation on the right reads a column along the inverse
map. This works with arbitrary Gaussian input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open SpreadRestriction (select subst_select select_at entry)
open GaussianRationalPermutationSum (contract subst_contract boundedRange subst_boundedRange range_at inverse_at)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open GaussianScalarColumnSelection (cell_congr)
open SpreadInducedAction (commutes subst_commutes stable subst_stable)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianVandermondeCompletionElimination (delta_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def line : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem line_at (A i j : PTm n) :
    Γ ⊢[PRAAx] inst2 line j (pairT A i) ≐ cell A i j := by
  ipra_eval [line,subst_cell]

theorem permuted_column (f g : PTm 2) (M u A i j : PTm n)
    (h : Γ ⊢[PRAAx] contract f g M u) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (rightMap A (select f M M u) M M M) i j ≐ recode (cell A i (inst2 g j u)) := by
  have hk := range_at _ _ _ _ h.andE₂.andE₁ hj
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta line M _ (pairT A i) hk).eqTrans (recode_congr (line_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody line) M _
    (pairT (inst2 g j u) (pairT A i)) ?_
  ipra_enter [ht] with [h,hj] using [subst_select,subst_scalarData,subst_contract]
  have s := (SpreadRestriction.entry f _ _ _ _ _ ht hj).eqTrans
    ((delta_symm _ _).eqTrans (inverse_delta f g _ _ _ _ h hj ht))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr s (line_at _ _ _).eqSymm).eqTrans (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm))

#print axioms permuted_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
