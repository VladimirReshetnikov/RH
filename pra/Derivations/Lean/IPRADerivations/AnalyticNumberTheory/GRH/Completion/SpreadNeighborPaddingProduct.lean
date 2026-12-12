import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddingBlock

/-! Products preserve the two blocks. The leading block of the
actual finite dot product is the shorter product because every
term in the omitted suffix vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalFiniteSum (sum_congr_bounded sum_canonical sum_index_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at
  sum_split sum_zero_of_terms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y A B M N i j : PTm n}

theorem leading (h : Γ ⊢[PRAAx] le M N)
    (x : Γ ⊢[PRAAx] block X A M N) (y : Γ ⊢[PRAAx] block Y B M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (rightMap X Y N N N) i j ≐ cell (rightMap A B M M M) i j := by
  refine (right_map_cell _ _ _ _ _ _ _ (le_trans hi h) (le_trans hj h)).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_index_congr scalarBody (eq_add_of_le h) (.eqRefl _)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ _ _ _).eqTrans ?_)
  refine (qadd_congr (.eqRefl _) (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_)).eqTrans
    ((qadd_commutative _ _).eqTrans ((qzero_add _ (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqTrans (Prf.eqTrans ?_
      (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)))
  · ipra_enter [hk] with [h,x,hi] using [subst_block,subst_scalarData,subst_qzero]
    have a : _ ⊢[PRAAx] lt (Syn.shift M + var 0) (Syn.shift N) :=
      lt_congr (.eqRefl _) (eq_add_of_le h).eqSymm (by simp only [Syn.shift]; ipra_le sl hk)
    have b := (mixed_at x hi a (le_add_right _ _)).andE₁
    exact (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans
      ((qmul_congr b (.eqRefl _)).eqTrans (qmul_zero_left _)))
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk] with [x,y,hi,hj] using [subst_block,subst_scalarData]
    exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr
      (SpreadMatrixTrace.read x.andE₁ hi hk) (SpreadMatrixTrace.read y.andE₁ hk hj)).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)

theorem mixed_product (h : Γ ⊢[PRAAx] le M N)
    (x : Γ ⊢[PRAAx] block X A M N) (y : Γ ⊢[PRAAx] block Y B M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (e : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] mixed (rightMap X Y N N N) i j := by
  refine .andI ((right_map_cell _ _ _ _ _ _ _ (le_trans hi h) hj).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_)) ((right_map_cell _ _ _ _ _ _ _ hj (le_trans hi h)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_))
  · ipra_enter [hk] with [x,y,hi,hj,e] using [subst_block,subst_scalarData,subst_qzero]
    refine (scalar_body_at _ _ _ _ _).eqTrans ?_
    ipra_rcases lt_or_le (var 0) (Syn.shift M) as u | v with [x,y,hi,hj,hk,e]
    · exact (qmul_congr (.eqRefl _) (mixed_at y u hj e).andE₁).eqTrans (qmul_zero_right _)
    · exact (qmul_congr (mixed_at x hi hk v).andE₁ (.eqRefl _)).eqTrans (qmul_zero_left _)
  · ipra_enter [hk] with [x,y,hi,hj,e] using [subst_block,subst_scalarData,subst_qzero]
    refine (scalar_body_at _ _ _ _ _).eqTrans ?_
    ipra_rcases lt_or_le (var 0) (Syn.shift M) as u | v with [x,y,hi,hj,hk,e]
    · exact (qmul_congr (mixed_at x u hj e).andE₂ (.eqRefl _)).eqTrans (qmul_zero_left _)
    · exact (qmul_congr (.eqRefl _) (mixed_at y hi hk v).andE₂).eqTrans (qmul_zero_right _)

theorem product (h : Γ ⊢[PRAAx] le M N)
    (x : Γ ⊢[PRAAx] block X A M N) (y : Γ ⊢[PRAAx] block Y B M N) :
    Γ ⊢[PRAAx] block (rightMap X Y N N N) (rightMap A B M M M) M N := by
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] with [h,x,y] using [subst_block,subst_rightMap,subst_cell]
    exact leading h x y hi hj
  · ipra_enter [hi,hj,e] with [h,x,y] using [subst_block,subst_rightMap,subst_mixed]
    exact mixed_product h x y hi hj e

#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding
