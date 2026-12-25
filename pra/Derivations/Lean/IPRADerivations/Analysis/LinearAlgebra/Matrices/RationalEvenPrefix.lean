import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedPairs

/-! # Accumulating even rows by extending the inner dimension -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalSignedTranspose

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalBlockTriangular (zeroMat matAdd subst_matAdd matAdd_at)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_refl rationalEq_add_congr)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matMul_zero_inner)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evenPrefix (G d b : PTm n) := matMul (evenRow d) G one (b*two) d

ipra_subst evenPrefix [subst_matMul,subst_evenRow]

theorem prefix_zero (G d : PTm n) :
    Γ ⊢[PRAAx] matEq (evenPrefix G d zero) (zeroMat one d) one d := by
  unfold evenPrefix
  ipra_rw [zero_mul two] using [subst_matEq,subst_matMul]
  exact matMul_zero_inner _ _ _ _

theorem prefix_succ {d G b U : PTm n} (he : Γ ⊢[PRAAx] lt (b*two+zero) d)
    (ho : Γ ⊢[PRAAx] lt (b*two+one) d)
    (row : Γ ⊢[PRAAx] matEq (subMat G (b*two+zero) zero one d) U one d) :
    Γ ⊢[PRAAx] matEq (evenPrefix G d (succ b)) (matAdd (evenPrefix G d b) U one d) one d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [he,ho,row] using [subst_matEq,subst_subMat,subst_evenPrefix,
    subst_matAdd,subst_cell,subst_rationalEq,InductTactics.subst_two]
  ipra_scope [i,j] _ Δ shifting [d,G,b,U]
  ipra_rw [Order.eq_zero_of_lt_one hi] using [subst_rationalEq,subst_cell]
  have hz : Δ ⊢[PRAAx] lt zero one := le_refl one
  have read := (subMat_at G' (b'*two+zero) zero one d' zero j hz hj).eqTrans
    (cell_congr (.eqRefl _) (add_zero _) (zero_add _))
  have hit := rationalEq_trans (selector_pair G' j he ho)
    (rationalEq_trans (rationalEq_of_eq read.eqSymm) (matEq_at row hz hj))
  refine rationalEq_trans (pair_prefix (evenRow d') G' b' hz hj) ?_
  exact rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) hit)
    (rationalEq_of_eq (matAdd_at (evenPrefix G' d' b') U' one d' zero j hz hj).eqSymm)

#print axioms subst_evenPrefix
#print axioms prefix_zero
#print axioms prefix_succ

end LeanProofs.IPRA.Analysis.RationalSignedTranspose
