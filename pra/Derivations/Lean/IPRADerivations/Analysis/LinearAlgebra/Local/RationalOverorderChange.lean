import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderRegular

/-! # Change of basis for regular matrices and products

The factor C clears the denominator of exactly one basis
vector in the multiplication law. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalStarAlgebraTraceForm (colOfMat_at)
open RationalMatrixScaling (scaleMat_mul_right)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (subst_colOfMat algMul regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T j k : PTm n}

theorem over_change (X : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode C) G d d) (regRep (overTable E G d C) d X) d d d)
      (multiplied E G d (matMul G X d d one)) d d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [ord,ig,pg,hc,closed] using [subst_orderData,subst_integerRect,
    subst_weight,subst_overClosed,subst_overTable,subst_rationalEq,subst_cell,subst_matMul,
    subst_scaleMat,subst_natCode,subst_regRep,subst_multiplied]
  ipra_scope [_,_] sh _
  have col := over_regular_column (sh X) ord ig pg hc closed hj
  exact ipra_chain rationalEq_trans [rationalEq_of_eq (colOfMat_at _ _ _ _ hi).eqSymm,
    matEq_at col hi (le_refl one),rationalEq_of_eq (colOfMat_at _ _ _ _ hi)]

theorem over_product (X Y : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C) :
    Γ ⊢[PRAAx] matEq
      (scaleMat (natCode C) (matMul G (algMul (overTable E G d C) d X Y) d d one) d one)
      (algMul E d (matMul G X d d one) (matMul G Y d d one)) d one :=
  ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode C) G _ d d one),
    matMul_replace_left Y one (over_change X ord ig pg hc closed),
    matMul_assoc _ G Y d d d one]

#print axioms over_change
#print axioms over_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
