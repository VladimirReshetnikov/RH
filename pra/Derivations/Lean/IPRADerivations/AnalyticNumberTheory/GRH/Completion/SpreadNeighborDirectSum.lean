import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborUnitRows

/-! The determinant of a split trace form factors into its two
principal determinants. The product factorization uses the
original leading block padded on the right and the original
trailing block padded on the left. Neither block must be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (subst_scalarData scalar_body_at)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianScalarDeterminantLastRowTransport (normalized_read_value)
open GaussianRationalValueEquality (valueEqual subst_valueEqual value_equal_of_code)
open SpreadNeighborBezout (column column_at)
open SpreadNeighborPadding (block subst_block pad subst_pad mixed_at pad_block mixed_product inside last_column)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X A M N i j : PTm n}

theorem first_row (X Y : PTm n) (h : Γ ⊢[PRAAx] le M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (front X M N) Y N N N) i j ≐ recode (cell Y i j) := by
  have l := le_trans hi h
  refine (right_map_cell _ _ _ _ _ _ _ l hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta column N i (pairT Y j) l).eqTrans
      (recode_congr (column_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _
    (GaussianRationalMatrixFiniteSums.deltaBody column) N _ (pairT i (pairT Y j)) ?_
  ipra_enter [hk] with [hi,h] using [subst_scalarData,subst_front]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (before _ h hi hk) (column_at _ _ _).eqSymm).eqTrans
      (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm)

theorem joined (h : Γ ⊢[PRAAx] le M N) (b : Γ ⊢[PRAAx] block X A M N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] valueEqual (cell (rightMap (front X M N) (pad X M N) N N N) i j) (cell X i j) := by
  have r := front_block h b
  have s := pad_block X h
  ipra_rcases lt_or_le i M as a | a with [h,b,r,s,hi,hj]
  · ipra_rcases lt_or_le j M as c | c with [h,b,r,s,a,hj]
    · exact normalized_read_value ((first_row X _ h a hj).eqTrans (recode_congr (inside X h a c)))
    · exact value_equal_of_code ((mixed_product h r s a hj c).andE₁.eqTrans
        (mixed_at b a hj c).andE₁.eqSymm)
  · ipra_rcases lt_or_le j M as c | c with [h,b,r,s,a,hi,hj]
    · exact value_equal_of_code ((mixed_product h r s c hi a).andE₂.eqTrans
        (mixed_at b c hi a).andE₂.eqSymm)
    · exact normalized_read_value ((last_column _ X hi hj c).eqTrans (recode_congr (after X hi hj a)))

theorem direct_sum (h : Γ ⊢[PRAAx] le M N) (b : Γ ⊢[PRAAx] block X A M N) :
    Γ ⊢[PRAAx] scalarDet X N ≐ qmul (scalarDet A M) (trailing X M N) := by
  have u := (padded X h).eqTrans (SpreadNeighborDeterminantPull.congr b.andE₁)
  refine Prf.eqTrans ?_ ((SpreadNeighborDeterminantPull.product _ _ _).eqTrans
    ((qmul_congr (front_det X h) u).eqTrans (qmul_commutative _ _)))
  apply Prf.eqSymm
  apply scalar_det_congr
  ipra_enter [hi,hj] with [h,b] using [subst_block,subst_rightMap,subst_pad,subst_front,subst_valueEqual,subst_cell]
  exact joined h b hi hj

#print axioms direct_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant
