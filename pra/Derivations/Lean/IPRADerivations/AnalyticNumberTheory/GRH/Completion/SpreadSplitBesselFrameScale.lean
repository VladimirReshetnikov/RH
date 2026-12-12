import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCapture

/-! A common scale on all the projected columns contributes
its square to every Gram entry, including off-diagonal entries. -/

set_option autoImplicit false
set_option maxHeartbeats 205000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem product_scale (a x y : PTm n) :
    Γ ⊢[PRAAx] qmul (point (qmul (naturalPoint a) x)) (qmul (naturalPoint a) y) ≐
      qmul (naturalPoint (a*a)) (qmul (point x) y) := by
  have e := (point_mul (Γ := Γ) (naturalPoint a) x).eqTrans
    (qmul_congr (real_natural a) (.eqRefl _))
  refine (qmul_congr e (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (natural_point_mul a a) (.eqRefl _)))
  ipra_gauss_eq

theorem gram_entry (H X M d a i j : PTm n)
    (hx : Γ ⊢[PRAAx] same X (stretch H M d a) M d)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (gram X M d) i j ≐ qmul (naturalPoint (a*a)) (cell (gram H M d) i j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))
  unfold scalarDot
  ipra_qsum_congr [hk] with [hi,hj,hx] using [subst_scalarData,subst_adjoint,
    subst_naturalPoint,subst_stretch,subst_same]
  have l := (read hx hk hi).eqTrans (stretch_at _ _ _ _ _ _ hk hi)
  have r := (read hx hk hj).eqTrans (stretch_at _ _ _ _ _ _ hk hj)
  have s := (adjoint_at _ _ _ _ _ hk hi).eqTrans (point_congr l)
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr s r).eqTrans
    ((product_scale _ _ _).eqTrans (qmul_congr (.eqRefl _) ?_)))
  exact (qmul_congr (adjoint_at _ _ _ _ _ hk hi).eqSymm (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm

#print axioms gram_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
