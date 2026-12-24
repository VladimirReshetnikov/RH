import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderScalar

/-! # Composition of the basis actions in scaled coordinates

Multiplying two actions introduces a second factor of C. Cancel
one factor against the scale in the product column and the other
with the invertible change of basis. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixScaling (scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalStarAlgebraTraceForm (regRep_scale regRep_congr_matEq regRep_algMul)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U j k : PTm n}

private theorem compose {P Q : PTm n}
    (left : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode C) G d d) P d d d)
      (matMul X G d d d) d d)
    (right : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode C) G d d) Q d d d)
      (matMul Y G d d d) d d) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode C)
      (matMul (scaleMat (natCode C) G d d) (matMul P Q d d d) d d d) d d)
      (matMul (matMul X Y d d d) G d d d) d d := by
  have h := matEq_trans (matMul_replace_left Q d left) (matMul_assoc X G Q d d d d)
  exact ipra_chain matEq_trans [
    scaleMat_congr_matEq (rationalEq_refl _) h,
    matEq_symm (scaleMat_mul_left _ X _ d d d),
    matMul_congr_right X d d d (matEq_trans (matEq_symm (scaleMat_mul_right _ G Q d d d)) right),
    matEq_symm (matMul_assoc X Y G d d d d)]

theorem over_assoc (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] lt k d) :
    let F := overTable E G d C
    Γ ⊢[PRAAx] matEq (matMul (entry F j) (entry F k) d d d)
      (regRep F d (colOfMat (entry F j) k d)) d d := by
  intro F
  let Z := colOfMat (entry F j) k d
  have ij := compose (over_action ord ig pg hc closed hj).andE₂
    (over_action ord ig pg hc closed hk).andE₂
  have col := matEq_trans (matEq_symm (over_column ord ig pg hc closed hj hk))
    (scaleMat_mul_right (natCode C) G Z d d one)
  have r := matEq_trans (regRep_congr_matEq (E := E) col) (regRep_scale _ E d _)
  apply cancel_left (scale_positive ig pg hc)
  apply cancel_scale hc
  exact ipra_chain matEq_trans [ij,
    matMul_congr_left G d d d (matEq_trans
      (matEq_symm (regRep_algMul E e d _ _ ord.andE₁.andE₁.andE₁)) r),
    scaleMat_mul_right _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (over_change Z ord ig pg hc closed))]

theorem over_commute (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] lt k d) :
    let F := overTable E G d C
    Γ ⊢[PRAAx] matEq (matMul (entry F j) (entry F k) d d d)
      (matMul (entry F k) (entry F j) d d d) d d := by
  have sym := over_symmetric ord ig pg hc closed hk
  have cols : Γ ⊢[PRAAx] matEq (colOfMat (entry (overTable E G d C) j) k d)
      (colOfMat (entry (overTable E G d C) k) j d) d one := by
    ipra_elim sym at j with [hj] using [RationalSymmetricProduct.symmetricAt,subst_matEq,subst_entry,subst_colOfMat]
  exact ipra_chain matEq_trans [over_assoc ord ig pg hc closed hj hk,
    regRep_congr_matEq cols,matEq_symm (over_assoc ord ig pg hc closed hk hj)]

#print axioms over_assoc
#print axioms over_commute

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
