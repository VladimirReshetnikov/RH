import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianIntegerTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadInducedIdentity

/-! A Gaussian identity certificate with a signed right inverse gives
an integral section of the rational reading of the same table. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalIntegerTable

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction (identity_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCoefficientCertificate
  (integerTable literal_table subst_integerTable)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram (literal subst_literal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open RationalArgmin (subst_rationalEq)
open RationalGaussianEmbedding (embed embed_canonical rational_equal_of_embed)
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (subst_matrix)
open private identity_entry from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z b k U i j : PTm n}

theorem signed_product (U : PTm n) (h : Γ ⊢[PRAAx] integralCells Z b k)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] embed (cell (matMul (lift Z b k) (literal U k b) b k b) i j) ≐
      cell (rightMap Z (integerTable U k b) b k b) i j := by
  refine (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [h,hi,hj] using [subst_scalarData,subst_matrix,subst_lift,
    subst_literal,subst_integerTable,subst_integralCells]
  have e := qmul_congr (embedded h hi ht) (literal_table (Syn.shift U) _ _ _ _ ht hj)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    (e.eqTrans ((qmul_recode_left _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem section_of_identity (h : Γ ⊢[PRAAx] integralCells Z b k)
    (inv : Γ ⊢[PRAAx] identityCells (rightMap Z (integerTable U k b) b k b) b) :
    Γ ⊢[PRAAx] matEq (matMul (lift Z b k) (literal U k b) b k b) (identityMat b) b b := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h,inv] using [subst_matMul,subst_lift,subst_literal,subst_identityMat,
    subst_cell,subst_rationalEq,subst_integralCells,subst_identityCells,subst_rightMap,subst_integerTable]
  ipra_scope [i,j] sh Δ
  apply rational_equal_of_embed
  exact (recode_eq _ (embed_canonical _)).eqSymm.eqTrans
    ((recode_congr (signed_product (sh U) h hi hj)).eqTrans
      ((identity_at _ _ _ _ inv hi hj).eqTrans (identity_entry hi hj).eqSymm))

#print axioms signed_product
#print axioms section_of_identity

end LeanProofs.IPRA.Analysis.RationalIntegerTable
