import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKernel

/-! Translate the second index in the double sum from h to
g k. The unitary action cancels g and the regular projection
supplies the coefficient at the inverse column. -/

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
open GaussianRationalFubini (row_entry rowFirst)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_term (p q inv D : PTm 2) (G P M z y g k i j : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] regular_row p q inv D G P M z y g)
    (hk : Γ ⊢[PRAAx] lt k G) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    let V := adjoint (inst2 D g y) M M
    Γ ⊢[PRAAx] inst3 (shifted inv D) g k (shiftData P z i j y) ≐
      GaussianRationalFubini.row (sweep firstRow D) (inst2 p k (pairT g z)) M (args P V i j y) := by
  dsimp only
  have hr := range_at _ _ _ _ h.andE₁.andE₁.andE₁ hk
  have c := (coeff_value hp hG hr).eqTrans (match_at h.andE₂.andE₂.andE₂ hk)
  have e := (read (motion_at h.andE₁ hk) hi hj).eqSymm.eqTrans
    (right_map_cell _ _ _ _ _ _ _ hi hj)
  refine (shifted_at _ _ _ _ _ _ _ _ _).eqTrans ((qmul_congr c.eqSymm e).eqTrans ?_)
  unfold scalarDot
  ipra_qsum_congr [hl] using [subst_scalarData,subst_point,subst_args,subst_adjoint]
  exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _)).eqTrans (sweep_at _ _ _ _ _ _ _ _ _).eqSymm

theorem shifted_row (p q inv D : PTm 2) (G P M z y g i j : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] regular_row p q inv D G P M z y g)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    let V := adjoint (inst2 D g y) M M
    Γ ⊢[PRAAx] GaussianRationalFubini.row (shifted inv D) g G (shiftData P z i j y) ≐
      cell (rightMap V (combination firstRow D G M P y) M M M) i j := by
  dsimp only
  refine Prf.eqTrans ?_ (sweep_left firstRow D _ _ _ _ _ _ _ hi hj)
  refine RegularFrame.reindex _ _ _ _ _ _ _ _ h.andE₁.andE₁ ?_
  unfold orthogonal at hp
  ipra_enter [hk] with [hp,hG,h,hi,hj] using [subst_adjoint,subst_args,subst_shiftData,
    subst_same,subst_rightMap,subst_regular_row]
  rw [← GaussianRationalFubini.row_body_at,← GaussianRationalFubini.row_sum_body_at]
  exact (row_entry _ _ _ _).eqTrans
    ((shifted_term _ _ _ _ _ _ _ _ _ _ _ _ _ hp hG h hk hi hj).eqTrans
      (GaussianRationalFubini.row_sum_at _ _ _ _).eqSymm)

#print axioms shifted_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
