import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRestricted

/-! The weights of the convolution are read directly from
the first row of the projector. Restore the coefficient scale
only after taking the weighted sum. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr point_mul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at coeff coeff_at)
open SpreadGramError (mixed_at real_natural centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read)
open SpreadLevelScale (coefficient)
open SpreadRamifiedBudget (accuracy)
open SpreadOrthogonalProjector (gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstRow : PTm 2 := cell (var 1) zero (var 0)

theorem first_at (P g : PTm n) :
    Γ ⊢[PRAAx] inst2 firstRow g P ≐ cell P zero g := by
  ipra_eval [inst2,firstRow,subst_cell]

theorem scaled_first (k P g : PTm n) :
    Γ ⊢[PRAAx] point (inst2 coeff g (pairT k P)) ≐
      qmul (naturalPoint k) (point (inst2 firstRow g P)) :=
  (point_congr (coeff_at _ _ _)).eqTrans ((point_mul _ _).eqTrans
    (qmul_congr (real_natural k) (point_congr (first_at _ _).eqSymm)))

theorem combo_at (X T : PTm 2) (x y i j g : PTm n) :
    Γ ⊢[PRAAx] inst2 (SpreadGramError.mixedTerm X (entries T)) g
      (pairT x (pairT i (pairT j y))) ≐
      qmul (point (inst2 X g x)) (cell (inst2 T g y) i j) :=
  (mixed_at _ _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (SpreadClassPairing.entry_at _ _ _ _ _))

theorem scale_first (U : PTm 2) (G k P d z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (combination coeff U G d (pairT k P) z) i j ≐
      qmul (naturalPoint k) (cell (combination firstRow U G d P z) i j) := by
  refine (combination_at _ _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm))
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] using [subst_naturalPoint]
  exact (combo_at _ _ _ _ _ _ _).eqTrans ((qmul_congr (scaled_first _ _ _) (.eqRefl _)).eqTrans
    ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
      (qmul_congr (.eqRefl _) (combo_at _ _ _ _ _ _ _).eqSymm)))

#print axioms scale_first

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
