import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselShift

/-! Sum the correlation over the residual group element first.
For fixed g the row of the kernel gives the g-th summand in
the product of the adjoint operator with the operator. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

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

theorem by_rows (p q inv D : PTm 2) (G P M z y g i j : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] regular_row p q inv D G P M z y g)
    (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    let L := combination firstRow D G M P y
    Γ ⊢[PRAAx] GaussianRationalFubini.row (correlation inv D) g G (shiftData P z i j y) ≐
      GaussianRationalFubini.row (rightKernel firstColumn (stars D)) g M
        (args P L i j (pairT M y)) := by
  dsimp only
  have r := (shifted_row p q inv D G P M z y g i j hp hG h hi hj).eqTrans
    (right_map_cell _ _ _ _ _ _ _ hi hj)
  ipra_rw [← stars_at D g M y] at r using [GaussianRationalMatrixFiniteSums.subst_scalarDot]
  refine Prf.eqTrans ?_ ((qmul_congr (coeff_dual hp hG hg).eqSymm r).eqTrans ?_)
  · ipra_qsum_congr [hk] using [subst_shiftData,subst_cell]
    exact correlation_at _ _ _ _ _ _ _ _ _
  · unfold scalarDot
    ipra_qsum_congr [hk] using [subst_scalarData,subst_args,subst_combination,subst_point]
    exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _)).eqTrans
      (right_kernel_at _ _ _ _ _ _ _ _ _).eqSymm

theorem correlation_gram (p q inv D : PTm 2) (G P M z y i j : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] regular p q inv D G P M z y)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (gram (combination firstRow D G M P y) M M) i j ≐
      rowFirst (correlation inv D) G G (shiftData P z i j y) := by
  have a := post (combination firstRow D G M P y) M (adjoint_sum D G P M y hp hG)
  refine (read a hi hj).eqTrans ((apply_at _ _ _ _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  unfold orthogonal at hp
  ipra_qsum_congr [hg] with [hp,hG,h,hi,hj] using [subst_same,subst_rightMap,subst_adjoint,
    subst_regular,subst_combination,subst_args,subst_shiftData]
  exact (by_rows _ _ _ _ _ _ _ _ _ _ _ _ hp hG (regular_at h hg) hg hi hj).eqSymm

#print axioms correlation_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
