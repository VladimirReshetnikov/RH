import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeTiles

/-! The column-major table of complementary amplitudes has
the same second moment after taking the adjoint of each row
matrix. No canonical-entry assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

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

theorem packed_adjoint (E : PTm 2) (B d h i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i B) :
    let X := packedRows (stars E) B d (pairT d h)
    let Y := packedRows E B d h
    Γ ⊢[PRAAx] cell (rowGram X B (d*d)) i i ≐ cell (rowGram Y B (d*d)) i i := by
  intro X Y
  have r := packed_row (stars E) B d (pairT d h) i hi
  ipra_rw [stars_at E i d h] at r using [SpreadRepeatedEnergy.subst_flattened]
  exact (row_energy X _ _ _ _ hd hi r).eqTrans ((adjoint_energy _ _ _).eqTrans
    (row_energy Y _ _ _ _ hd hi (packed_row E _ _ _ _ hi)).eqSymm)

theorem packed_moment (E : PTm 2) (B d h : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let X := packedRows (stars E) B d (pairT d h)
    let Y := packedRows E B d h
    Γ ⊢[PRAAx] massSq X B (d*d) ≐ massSq Y B (d*d) := by
  intro X Y
  refine (cyclic (adjoint X B (d*d)) X (d*d) B).eqTrans (Prf.eqTrans ?_
    (cyclic (adjoint Y B (d*d)) Y (d*d) B).eqSymm)
  unfold SpreadMatrixTrace.tr
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  dsimp only [X,Y]
  ipra_enter [hi] with [hd] using [subst_adjoint,subst_rightMap,subst_packedRows]
  rw [diagonal_at,diagonal_at]
  exact packed_adjoint E _ _ _ _ hd hi

#print axioms packed_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
