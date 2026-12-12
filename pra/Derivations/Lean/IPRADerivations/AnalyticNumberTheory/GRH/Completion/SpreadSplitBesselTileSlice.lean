import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTileColumns

/-! Read all columns of one class as a rectangular matrix. The
short product of A with a translated adjoint uses only this
slice of A and the adjoint of the local matrix. -/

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
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalConjugation (point_zero point_congr)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData sum_zero_of_terms)
open SpreadOrthogonalProjector (gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sliceBody : PTm 3 :=
  cell (fstT (var 2)) (var 0) (sndT (var 2) + var 1)

def slice (A C L a : PTm n) :=
  GaussianRationalFiberVandermonde.table sliceBody (C*L) L (pairT A (a*L))

ipra_subst slice

theorem slice_at (A C L a i t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (C*L)) (ht : Γ ⊢[PRAAx] lt t L) :
    Γ ⊢[PRAAx] cell (slice A C L a) i t ≐ cell A i (a*L+t) := by
  refine (table_lookup _ _ _ _ _ _ hi ht).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 sliceBody i t (pairT A (a*L)) ≐ _
  ipra_eval [sliceBody,subst_cell]

def shiftedSlice (P M : PTm 2) (A C L z a : PTm n) :=
  rightMap (slice A C L (inst2 P a z)) (adjoint (inst2 M a z) L L) (C*L) L L

ipra_subst shiftedSlice

theorem tile_short (P M : PTm 2) (A C L z i j a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a C) (hi : Γ ⊢[PRAAx] lt i (C*L)) (hj : Γ ⊢[PRAAx] lt j (C*L))
    (e : Γ ⊢[PRAAx] inst2 P (quo j L) z ≐ a) :
    Γ ⊢[PRAAx] stripDot A (adjoint (tiles P M C L z) (C*L) (C*L)) L i j a ≐
      cell (shiftedSlice P M A C L z (quo j L)) i (rem j L) := by
  have hl := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hj)
  have r := (div_mod_at (x := j) (Common.pos_of_one_le hl)).andE₂
  unfold shiftedSlice stripDot
  ipra_rw [e] using [subst_slice,subst_rightMap,subst_cell]
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi r).eqSymm
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [ha,hi,hj,e] using [subst_tiles,subst_slice,subst_adjoint,subst_scalarData]
  ipra_scope t sh Δ shifting [L,a]
  refine (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm))
  ipra_rw [mul_comm L' a'] using [subst_cell,GaussianRationalHorner.subst_qmul]
  exact qmul_congr (slice_at _ _ _ _ _ _ hi ht).eqSymm (tile_adjoint _ _ _ _ _ _ _ _ ha ht hj e)

#print axioms slice_at
#print axioms tile_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
