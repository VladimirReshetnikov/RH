import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRawAdjoint

/-! Orient the full error table as in the right multiplication
formulas. Passing to adjoints preserves its total second
moment without a change in the numerical allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadSingular (field subst_field nonempty)
open SpreadMatrixTrace (same subst_same read chain flip pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadInducedAction (identity_of_same same_self)
open GaussianRationalConjugation (point point_congr point_mul point_sub)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadGramError (sub_congr real_natural)
open SpreadRepeatedEnergy (flattened row_energy)
open SpreadMatrixCompression (rowGram subst_rowGram)
open SpreadMatrixCompression renaming energy → massSq
open SpreadMatrixTrace (cyclic diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjoint_moment (H W : PTm 2) (B d h w : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let X := rawTable (stars H) (stars W) B d (pairT d h) (pairT d w)
    let Y := rawTable H W B d h w
    Γ ⊢[PRAAx] massSq X B (d*d) ≐ massSq Y B (d*d) := by
  intro X Y
  refine (cyclic (adjoint X B (d*d)) X (d*d) B).eqTrans (Prf.eqTrans ?_
    (cyclic (adjoint Y B (d*d)) Y (d*d) B).eqSymm)
  unfold SpreadMatrixTrace.tr
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  dsimp only [X,Y]
  ipra_enter [hi] with [hd] using [subst_adjoint,subst_rightMap,subst_rawTable]
  rw [diagonal_at,diagonal_at]
  exact adjoint_row H W _ _ _ _ _ hd hi

theorem adjoint_budget (H W : PTm 2) (B d h w a b : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (budget : Γ ⊢[PRAAx] SpreadClassMass.price a b (massSq (rawTable H W B d h w) B (d*d))) :
    let X := rawTable (stars H) (stars W) B d (pairT d h) (pairT d w)
    Γ ⊢[PRAAx] SpreadClassMass.price a b (massSq X B (d*d)) := by
  dsimp only
  ipra_rw [adjoint_moment H W B d h w hd] using [SpreadClassMass.subst_price]
  exact budget

#print axioms adjoint_moment
#print axioms adjoint_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
