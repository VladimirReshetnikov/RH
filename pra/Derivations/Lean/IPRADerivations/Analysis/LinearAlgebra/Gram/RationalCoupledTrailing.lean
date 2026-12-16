import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnShear
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Determinants of products supported on the trailing columns

The bottom h rows determine the action on the last h coordinates.
Subtracting the product from the identity leaves a block upper
triangular matrix, so only that action contributes to the determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat subst_hcatMat subMat)
open RationalBlockPartitions (split_rows lower bot)
open RationalBlockTriangular (zeroMat subst_zeroMat matNeg matEq_hcatMat matEq_vcatMat
  matMul_zero_right matMul_zero_left matMul_hcat_vcat matAdd_congr_matEq matAdd_zero_left
  matAdd_zero_right matAdd_comm matAdd_neg_cancel determinant_blockUpperTri)
open RationalBorderPairing (hcat_zero)
open RationalColumnShear (add_hcat)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl
  rationalEq_of_eq multiply_one_left rationalEq_recode)
open RationalLocalDefect (matEq_vcat_subMat matEq_eq_matNeg_of_matAdd_zero matMul_subMat_rows)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V p h : PTm n}

def tailCols (A p h : PTm n) := hcatMat (zeroMat (p+h) p) A (p+h) p h

ipra_subst tailCols [subst_hcatMat,subst_zeroMat]

private theorem sub_tail (X Y Z r p h : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (hcatMat X Y r p h) (hcatMat (zeroMat r p) Z r p h) r (p+h))
      (hcatMat X (matSub Y Z r h) r p h) r (p+h) := by
  have neg : Γ ⊢[PRAAx] matEq (hcatMat (zeroMat r p) (matNeg Z r h) r p h)
      (matNeg (hcatMat (zeroMat r p) Z r p h) r (p+h)) r (p+h) := by
    apply matEq_eq_matNeg_of_matAdd_zero
    refine matEq_trans (matAdd_comm _ _ r (p+h)) (matEq_trans (add_hcat _ _ _ _ r p h) ?_)
    exact matEq_trans (matEq_hcatMat (matAdd_zero_left _ r p) (matAdd_neg_cancel Z r h))
      (hcat_zero r p h)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ r (p+h)) (matEq_symm neg))
    (matEq_trans (add_hcat _ _ _ _ r p h)
      (matEq_hcatMat (matAdd_zero_right X r p) (matEq_refl _ r h)))

private theorem tail_row (A X Y r p h : PTm n) :
    let R := hcatMat X Y r p h
    Γ ⊢[PRAAx] matEq (matMul R (matSub (identityMat (p+h)) (tailCols A p h) (p+h) (p+h))
      r (p+h) (p+h)) (hcatMat X (matSub Y (matMul R A r (p+h) h) r h) r p h) r (p+h) := by
  intro R
  have prod := matEq_trans (matMul_hcat_right (Γ := Γ) R (zeroMat (p+h) p) A r (p+h) p h)
    (matEq_hcatMat (matMul_zero_right r (p+h) p R) (matEq_refl _ r h))
  exact matEq_trans (matMul_sub_right R _ _ r (p+h) (p+h))
    (matEq_trans (matSub_congr_matEq (matMul_id_right R r (p+h)) prod) (sub_tail X Y _ r p h))

theorem tail_det (eqA : Γ ⊢[PRAAx] matEq (subMat A p zero h h) U h h) :
    Γ ⊢[PRAAx] rationalEq (determinant (matSub (identityMat (p+h)) (tailCols A p h) (p+h) (p+h)) (p+h))
      (determinant (matSub (identityMat h) U h h) h) := by
  have last := matEq_trans (matMul_congr_right (lower p h) h (p+h) h (matEq_vcat_subMat (Γ := Γ) A p h h))
    (matEq_trans (bot _ _ p h h) eqA)
  have right := matSub_congr_matEq (matEq_refl (identityMat h) h h) last
  have low := matEq_trans (tail_row (Γ := Γ) A (zeroMat h p) (identityMat h) h p h)
    (matEq_hcatMat (matEq_refl _ h p) right)
  have split := matEq_trans (split_rows _ p h (p+h))
    (matEq_vcatMat (tail_row A (identityMat p) (zeroMat p h) p p h) low)
  refine rationalEq_trans (determinant_congr_matEq _ _ _ split)
    (rationalEq_trans (determinant_blockUpperTri _ _ _ p h) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat p) (rationalEq_refl _))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))

theorem coupled_trailing (eqA : Γ ⊢[PRAAx] matEq (subMat A p zero h h) U h h)
    (eqB : Γ ⊢[PRAAx] matEq (subMat B p zero h h) V h h) :
    Γ ⊢[PRAAx] rationalEq (determinant (matSub (identityMat (p+h))
      (matMul (tailCols B p h) (tailCols A p h) (p+h) (p+h) (p+h)) (p+h) (p+h)) (p+h))
      (determinant (matSub (identityMat h) (matMul V U h h h) h h) h) := by
  let T := tailCols B p h
  have prod : Γ ⊢[PRAAx] matEq (matMul T A (p+h) (p+h) h) (matMul B U (p+h) h h) (p+h) h := by
    refine matEq_trans (matMul_congr_right T (p+h) (p+h) h (matEq_vcat_subMat A p h h))
      (matEq_trans (matMul_hcat_vcat _ _ _ _ (p+h) p h h) ?_)
    exact matEq_trans (matAdd_congr_matEq (matMul_zero_left (p+h) p h _)
      (matMul_congr_right B (p+h) h h eqA)) (matAdd_zero_left _ (p+h) h)
  have cols := matEq_trans (matMul_hcat_right T (zeroMat (p+h) p) A (p+h) (p+h) p h)
    (matEq_hcatMat (matMul_zero_right _ _ _ T) prod)
  have sub := matSub_congr_matEq (matEq_refl (identityMat (p+h)) (p+h) (p+h)) cols
  refine rationalEq_trans (determinant_congr_matEq _ _ _ sub)
    (tail_det (A := matMul B U (p+h) h h) (p := p) ?_)
  exact matEq_trans (matEq_symm (matMul_subMat_rows B U p h (p+h) h h (le_refl _)))
    (matMul_congr_left U h h h eqB)

#print axioms tail_det
#print axioms coupled_trailing

end LeanProofs.IPRA.Analysis.RationalCoupled
