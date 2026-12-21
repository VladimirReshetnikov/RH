import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedMatrix

/-! # Averaging by a row of the identity -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (multiply_zero_left multiply_one_left rationalEq_trans rationalEq_of_eq
  rationalEq_recode)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalGreedySubspaceSelection (matSum_at)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalLocalInversion (scaleMat_at)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted_at subst_data)
open RationalSumSingle (sum_single_raw supportedAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i : PTm n}

namespace RationalMatrixFamilies

theorem mix_identity (X : PTm 2) (s x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (mix X (identityMat N) s N x i) (inst2 X i x) s s := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [hi] using [subst_mix,subst_identityMat,subst_inst2,subst_cell,subst_rationalEq]
  refine rationalEq_trans (rationalEq_of_eq (matSum_at _ _ _ _ _ _ hr hc)) ?_
  refine rationalEq_trans (sum_single_raw _ _ _ _ hi ?_) ?_
  · unfold supportedAt
    ipra_enter [hj,ne] with [hr,hc,hi] using [subst_data,subst_identityMat,subst_inst2,subst_scalarZero]
    refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
    refine (cell_congr (weighted_at _ _ _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
    refine (scaleMat_at _ _ _ _ _ _ hr hc).eqTrans ?_
    exact (multiply_congr ((row_at _ _ _).eqTrans (identityMat_off _ _ _ hi hj (Order.ne_symm ne)))
      (.eqRefl _)).eqTrans (multiply_zero_left _)
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _)
  refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
  refine (cell_congr (weighted_at _ _ _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine (scaleMat_at _ _ _ _ _ _ hr hc).eqTrans ?_
  exact (multiply_congr ((row_at _ _ _).eqTrans (identityMat_diag _ _ _ hi hi (.eqRefl _)))
    (.eqRefl _)).eqTrans (multiply_one_left _)

#print axioms mix_identity

end RationalMatrixFamilies

end LeanProofs.IPRA.Analysis
