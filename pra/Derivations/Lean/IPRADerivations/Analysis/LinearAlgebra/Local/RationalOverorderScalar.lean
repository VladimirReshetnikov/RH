import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderChange

/-! # The action of the original order on the new lattice

If G U = C X, then U acts in the new coordinates just as X
acts on their images under G. The old identity gives both
unit laws by cancellation and symmetry. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixScaling (scaleMat_mul_right)
open RationalStarAlgebraTraceForm
  (colOfMat_congr_matEq regRep_scale regRep_congr_matEq isRatAlg_leftUnit stdCol algCoords)
open RationalSymmetricProduct (regular_col)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (subst_colOfMat regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U j k : PTm n}

theorem over_scalar (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (eq : Γ ⊢[PRAAx] matEq (matMul G U d d one) (scaleMat (natCode C) X d one) d one) :
    Γ ⊢[PRAAx] matEq (matMul G (regRep (overTable E G d C) d U) d d d)
      (multiplied E G d X) d d := by
  apply cancel_scale hc
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode C) G _ d d d),
    over_change U ord ig pg hc closed,
    matMul_congr_left G d d d (matEq_trans (regRep_congr_matEq eq) (regRep_scale _ E d X)),
    scaleMat_mul_right _ _ _ _ _ _]

theorem over_left_unit (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (unit : Γ ⊢[PRAAx] matEq (matMul G U d d one) (scaleMat (natCode C) e d one) d one) :
    Γ ⊢[PRAAx] matEq (regRep (overTable E G d C) d U) (identityMat d) d d := by
  apply cancel_left pg
  exact ipra_chain matEq_trans [
    over_scalar ord ig pg hc closed unit,
    matMul_congr_left G d d d (isRatAlg_leftUnit ord.andE₁.andE₁.andE₁),
    matMul_id_left G d d, matEq_symm (matMul_id_right G d d)]

theorem over_right_unit (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (unit : Γ ⊢[PRAAx] matEq (matMul G U d d one) (scaleMat (natCode C) e d one) d one)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq (algCoords (entry (overTable E G d C) j) U d) (stdCol d j) d one :=
  matEq_trans (matEq_symm (regular_col U (over_symmetric ord ig pg hc closed hj) hj))
    (colOfMat_congr_matEq (over_left_unit ord ig pg hc closed unit) hj)

#print axioms over_scalar
#print axioms over_left_unit
#print axioms over_right_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
