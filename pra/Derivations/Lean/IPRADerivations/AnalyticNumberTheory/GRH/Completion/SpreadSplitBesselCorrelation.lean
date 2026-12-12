import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRows

/-! Summing over g first multiplies row zero of the regular
projection by its inverse-indexed column. Idempotence leaves
one coefficient, so the whole correlation is the original sum. -/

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

theorem by_columns (p q inv D : PTm 2) (G P M z y k i j : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] regular_row p q inv D G P M z y k) (hk : Γ ⊢[PRAAx] lt k G) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (correlation inv D) k G (shiftData P z i j y) ≐
      qmul (point (inst2 firstRow k P)) (cell (inst2 D k y) i j) := by
  have a := h.andE₂.andE₁
  have e := (right_map_cell _ _ _ _ _ _ _ hG a).eqSymm.eqTrans
    ((read hp.andE₂ hG a).eqTrans (h.andE₂.andE₂.andE₁.eqTrans (coeff_value hp hG hk).eqSymm))
  refine Prf.eqTrans ?_ (qmul_congr e (.eqRefl _))
  unfold scalarDot
  ipra_qsum_congr [hg] using [subst_scalarData,subst_shiftData,subst_cell]
  refine (correlation_at _ _ _ _ _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (shifted_at _ _ _ _ _ _ _ _ _)).eqTrans ?_)
  exact (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
    (qmul_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _))

theorem regular_gram (p q inv D : PTm 2) (G P M z y : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] regular p q inv D G P M z y) :
    let L := combination firstRow D G M P y
    Γ ⊢[PRAAx] same (gram L M M) L M M := by
  dsimp only
  unfold orthogonal at hp
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hp,hG,h] using [subst_same,subst_rightMap,subst_adjoint,
    subst_gram,subst_combination,subst_regular]
  refine (correlation_gram _ _ _ _ _ _ _ _ _ _ _ hp hG h hi hj).eqTrans
    (Prf.eqTrans ?_ (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm)
  ipra_qsum_fubini
  unfold SpreadGramError.inner
  ipra_qsum_congr [hk] with [hp,hG,h] using [subst_same,subst_rightMap,
    subst_adjoint,subst_regular,subst_shiftData]
  exact (by_columns _ _ _ _ _ _ _ _ _ _ _ _ hp hG (regular_at h hk) hk).eqTrans
    (combo_at _ _ _ _ _ _ _).eqSymm

#print axioms by_columns
#print axioms regular_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
