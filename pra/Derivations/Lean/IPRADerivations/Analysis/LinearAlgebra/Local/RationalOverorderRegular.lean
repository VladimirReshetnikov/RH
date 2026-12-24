import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderSymmetry

/-! # The regular action on a single column

Use symmetry to write the column of the new regular matrix
as a single basis action on X. This works for any rational X. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 830000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCoupled (algMul_comm)
open RationalLocalDefect (matMul_subMat_cols)
open RationalSymmetricProduct (regular_col)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T j k : PTm n}

theorem over_regular_column (X : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq
      (colOfMat (matMul (scaleMat (natCode C) G d d) (regRep (overTable E G d C) d X) d d d) j d)
      (colOfMat (multiplied E G d (matMul G X d d one)) j d) d one := by
  have f := (over_action ord ig pg hc closed hj).andE₂
  have col := regular_col X (over_symmetric ord ig pg hc closed hj) hj
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_subMat_cols _ _ _ _ j one d (le_congr (succ_eq_add_one j) (.eqRefl _) hj)),
    matMul_congr_right _ d d one col, matMul_replace_left X one f,
    matMul_assoc (regRep E d (colOfMat G j d)) G X d d d one,
    algMul_comm ord.andE₁.andE₁ _ _, multiplied_column _ _ _ hj]

#print axioms over_regular_column

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
