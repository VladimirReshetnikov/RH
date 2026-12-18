import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal

/-! # Scalar Gram blocks

A direct sum of square matrices with scalar Gram matrices has Gram
matrix equal to the corresponding diagonal metric tensored with the
identity on one block. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (select_one select_zero)
open RationalBlockSchur (blk subst_blk matEq_of_blk blk_matKron blk_identityMat_diag blk_identityMat_off)
open RationalBlockTriangular (matMul_zero_left matMul_zero_right)
open RationalDivision (rationalEq_of_eq)
open RationalFullRankSolver (blockBases subst_blockBases)
open RationalGramDiagonal (metric subst_metric weight_read)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalNaturalScaling (scale_zero)
open private diagonal_cell from
  IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitPlaceComparison

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m N x i j : PTm n} {w : PTm 2}

def scalarGrams (w : PTm 2) (F m N x : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  matEq (metricGram (identityMat (Syn.shift m)) (entry (Syn.shift F) (var 0)) (Syn.shift m) (Syn.shift m))
    (scaleMat (natCode (inst2 w (var 0) (Syn.shift x))) (identityMat (Syn.shift m))
      (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst scalarGrams [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_metricGram,subst_identityMat,
  subst_entry,subst_scaleMat,subst_natCode,subst_inst2]

theorem scalarGrams_at (h : Γ ⊢[PRAAx] scalarGrams w F m N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat m) (entry F i) m m)
      (scaleMat (natCode (inst2 w i x)) (identityMat m) m m) m m := by
  ipra_elim h at i with [hi] using [scalarGrams,subst_matEq,subst_metricGram,subst_identityMat,
    subst_entry,subst_scaleMat,subst_natCode,subst_inst2]

private theorem gram_at (h : Γ ⊢[PRAAx] scalarGrams w F m N x)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (metricGram (identityMat (N*m)) (blockBases F m N) (N*m) (N*m)) i j m)
      (blk (matKron (metric w N x) (identityMat m) N N m m) i j m) m m := by
  refine matEq_trans ?_ (matEq_symm (blk_matKron _ _ _ _ _ _ _ hi hj))
  ipra_cases eq_or_ne i j as [e,ne] with [h,hi,hj]
  · ipra_rw [← e] using [subst_matEq,subst_blk,subst_scaleMat,GaussianPolynomialDeterminantTerms.subst_cell]
    refine matEq_trans (project_metric hi hi hi hi (project_cols F m hi) (project_cols F m hi)
      (blk_identityMat_diag N m i i hi (.eqRefl _))) (matEq_trans (scalarGrams_at h hi) ?_)
    refine matEq_symm (scaleMat_congr_matEq (rationalEq_of_eq ?_) (matEq_refl _ _ _))
    exact (diagonal_cell _ _ _ _ hi hi).eqTrans
      ((select_one _ _ _ (eqb_of_eq (.eqRefl i))).eqTrans (weight_read _ _ _ _ hi))
  refine matEq_trans (project_metric hi hj hi hj (project_cols F m hi) (project_cols F m hj)
    (blk_identityMat_off N m i j hi hj ne)) ?_
  refine matEq_trans (matMul_congr_left _ _ _ _ (matMul_zero_right _ _ _ _))
    (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm ?_))
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq ?_) (matEq_refl _ _ _))
    (scale_zero _ _ _)
  exact (diagonal_cell _ _ _ _ hi hj).eqTrans (select_zero _ _ _ (eqb_of_ne ne))

theorem scalar_block_gram (h : Γ ⊢[PRAAx] scalarGrams w F m N x) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (N*m)) (blockBases F m N) (N*m) (N*m))
      (matKron (metric w N x) (identityMat m) N N m m) (N*m) (N*m) := by
  apply matEq_of_blk
  ipra_enter [hi,hj] with [h] using [subst_scalarGrams,subst_matEq,subst_blk,subst_metricGram,
    subst_identityMat,subst_blockBases,subst_matKron,subst_metric]
  exact gram_at h hi hj

#print axioms scalar_block_gram

end LeanProofs.IPRA.Analysis.RationalBlockProjection
