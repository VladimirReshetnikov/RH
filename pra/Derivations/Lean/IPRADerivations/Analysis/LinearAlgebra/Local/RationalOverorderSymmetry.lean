import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSymmetricProduct

/-! # Symmetry of the new structure constants

The two columns agree after multiplication by C G because they
are the two orders of the same product in the original algebra. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCoupled (algMul_comm)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalKernelProduct (cancel_left)
open RationalLocalDefect (matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat colOfMat_congr_matEq algMul)
open RationalSymmetricProduct (symmetricAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T j k : PTm n}

theorem over_column (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode C) G d d)
      (colOfMat (entry (overTable E G d C) j) k d) d d one)
      (algMul E d (colOfMat G j d) (colOfMat G k d)) d one := by
  have h := (over_action ord ig pg hc closed hj).andE₂
  exact ipra_chain matEq_trans [
    matMul_subMat_cols _ _ _ _ k one d (le_congr (succ_eq_add_one k) (.eqRefl _) hk),
    colOfMat_congr_matEq h hk, matEq_symm (multiplied_column _ _ _ hk)]

theorem over_symmetric (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] symmetricAt (overTable E G d C) d j := by
  unfold symmetricAt
  ipra_enter [hk] with [ord,ig,pg,hc,closed,hj] using [subst_orderData,subst_integerRect,
    subst_weight,subst_overClosed,subst_overTable,subst_matEq,subst_entry,subst_colOfMat]
  apply cancel_left (scale_positive ig pg hc)
  exact ipra_chain matEq_trans [over_column ord ig pg hc closed hk hj,
    algMul_comm ord.andE₁.andE₁ _ _, matEq_symm (over_column ord ig pg hc closed hj hk)]

#print axioms over_column
#print axioms over_symmetric

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
