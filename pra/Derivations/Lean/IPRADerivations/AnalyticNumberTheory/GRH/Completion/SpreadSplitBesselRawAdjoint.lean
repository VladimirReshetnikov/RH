import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselClassAction

/-! The raw discrepancy commutes with adjoints since its
normalizing factor is a natural number. This lets us bound the
moment in the same orientation as the column formulas. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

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

theorem raw_adjoint (A U d : PTm n) :
    Γ ⊢[PRAAx] same (raw (adjoint A d d) (adjoint U d d) d)
      (adjoint (raw A U d) d d) d d := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_cell,subst_raw,subst_adjoint]
  refine (raw_at _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((adjoint_at _ _ _ _ _ hj hi).eqTrans ((point_congr (raw_at _ _ _ _ _ hj hi)).eqTrans
      (point_sub _ _))).eqSymm)
  exact sub_congr (adjoint_at _ _ _ _ _ hj hi)
    ((qmul_congr (real_natural _).eqSymm (adjoint_at _ _ _ _ _ hj hi)).eqTrans (point_mul _ _).eqSymm)

theorem raw_flat (H W : PTm 2) (B d h w i : PTm n) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] flattened (rawTable H W B d h w) (raw (inst2 H i h) (inst2 W i w) d) d i := by
  have r := packed_row (discrepancy H W) B d (rawData d h w) i hi
  ipra_rw [discrepancy_at H W i d h w] at r using [SpreadRepeatedEnergy.subst_flattened]
  exact r

theorem adjoint_row (H W : PTm 2) (B d h w i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i B) :
    let X := rawTable (stars H) (stars W) B d (pairT d h) (pairT d w)
    let Y := rawTable H W B d h w
    Γ ⊢[PRAAx] cell (rowGram X B (d*d)) i i ≐ cell (rowGram Y B (d*d)) i i := by
  intro X Y
  have r := raw_flat (stars H) (stars W) B d (pairT d h) (pairT d w) i hi
  ipra_rw [stars_at H i d h,stars_at W i d w] at r using [SpreadRepeatedEnergy.subst_flattened,subst_raw]
  have f := match_flat hd r (raw_adjoint _ _ _)
  exact (row_energy X _ _ _ _ hd hi f).eqTrans ((adjoint_energy _ _ _).eqTrans
    (row_energy Y _ _ _ _ hd hi (raw_flat H W _ _ _ _ _ hi)).eqSymm)

#print axioms raw_adjoint
#print axioms adjoint_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
