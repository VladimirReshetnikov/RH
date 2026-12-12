import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTileSupport

/-! Within a pair of columns in class P(a), the contribution
of row block a is exactly the Gram entry of the small matrix.
For a column in a different class the entire sum is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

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

def tileDot (P M : PTm 2) (C L z i j a : PTm n) :=
  let V := tiles P M C L z
  stripDot (adjoint V (C*L) (C*L)) V L i j a

ipra_subst tileDot

theorem same_class (P M : PTm 2) (C L z i j a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a C) (hl : Γ ⊢[PRAAx] le one L)
    (hi : Γ ⊢[PRAAx] lt i (C*L)) (hj : Γ ⊢[PRAAx] lt j (C*L))
    (x : Γ ⊢[PRAAx] inst2 P a z ≐ quo i L) (y : Γ ⊢[PRAAx] inst2 P a z ≐ quo j L) :
    Γ ⊢[PRAAx] tileDot P M C L z i j a ≐
      cell (gram (inst2 M a z) L L) (rem i L) (rem j L) := by
  have r := (div_mod_at (x := i) (Common.pos_of_one_le hl)).andE₂
  have s := (div_mod_at (x := j) (Common.pos_of_one_le hl)).andE₂
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ r s).eqSymm
  unfold tileDot stripDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [ha,hi,hj,x,y,r] using [subst_tiles,subst_adjoint,subst_scalarData]
  ipra_scope t sh Δ shifting [L,a]
  refine (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm))
  ipra_rw [mul_comm L' a'] using [subst_cell,GaussianRationalHorner.subst_qmul]
  have u := (tile_row P M _ _ _ _ _ _ ha ht hi).eqTrans (sel_one (eqb_of_eq x))
  have v := (tile_row P M _ _ _ _ _ _ ha ht hj).eqTrans (sel_one (eqb_of_eq y))
  exact qmul_congr ((adjoint_at _ _ _ _ _ (Order.mul_add_lt_mul ha ht) hi).eqTrans
    ((point_congr u).eqTrans (adjoint_at _ _ _ _ _ ht r).eqSymm)) v

theorem other_class (P M : PTm 2) (C L z i j a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a C) (hi : Γ ⊢[PRAAx] lt i (C*L))
    (ne : Γ ⊢[PRAAx] neg (inst2 P a z ≐ quo i L)) :
    Γ ⊢[PRAAx] tileDot P M C L z i j a ≐ qzero := by
  unfold tileDot stripDot
  refine sum_zero_of_terms _ _ _ ?_
  ipra_enter [ht] with [ha,hi,ne] using [subst_tiles,subst_adjoint,subst_scalarData,subst_qzero]
  ipra_scope t sh Δ shifting [L,a]
  refine (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans ?_)
  ipra_rw [mul_comm L' a'] using [subst_cell,GaussianRationalHorner.subst_qmul]
  have e := (tile_row P M _ _ _ _ _ _ ha ht hi).eqTrans (sel_zero (eqb_of_ne ne))
  exact (qmul_congr ((adjoint_at _ _ _ _ _ (Order.mul_add_lt_mul ha ht) hi).eqTrans
    ((point_congr e).eqTrans point_zero)) (.eqRefl _)).eqTrans (qmul_zero_left _)

#print axioms same_class
#print axioms other_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
