import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftAlignment

/-! # Action of the level transformation on a split frame -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {M : PTm n}
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matMul_zero_right matMul_zero_left
  matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMetricPairing (shiftLift subst_shiftLift)

def top (G H E M R A J p b t : PTm n) :=
  let a := natCode M
  matAdd R (adjust (scaleMat a (dual G E b p) p b)
    (scaleMat a (scaleMat a (metricGram H E b p) p p) p p) A J p b t) p t

ipra_subst adjust [subst_matMul,subst_matSub]
ipra_subst top [subst_natCode,subst_dual,subst_adjust,subst_matAdd,subst_scaleMat,subst_metricGram]

theorem eichler_action (G H E M R A J p b t : PTm n) :
    let q := p+(b+p)
    let R' := top G H E M R A J p b t
    let A' := shiftLift A E (scaleMat (natCode M) J p t) b p t
    Γ ⊢[PRAAx] matEq (matMul (eichler G H E M p b) (stack R A J p b t) q q t)
      (stack R' A' J p b t) q t := by
  intro q R' A'
  have shift := matEq_trans (scaleMat_mul_right (Γ := Γ) (natCode M) E J b p t)
    (matEq_symm (scaleMat_mul_left _ E J b p t))
  exact matEq_trans (action _ _ _ R A J p b t)
    (matEq_vcatMat (matEq_refl R' p t) (matEq_vcatMat
      (matSub_congr_matEq (matEq_refl A b t) shift) (matEq_refl J p t)))

theorem shear_fixes (C B R : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul D A p b t) (zeroMat p t) p t) :
    let q := p+(b+p)
    let X := stack R A (zeroMat p t) p b t
    Γ ⊢[PRAAx] matEq (matMul (shear D C B p b) X q q t) X q t := by
  intro q X
  have dz := matEq_trans (matSub_congr_matEq h (matMul_zero_right p p t C)) (matSub_zero_right _ p t)
  have bz := matEq_trans (matSub_congr_matEq (matEq_refl (Γ := Γ) A b t)
    (matMul_zero_right b p t B)) (matSub_zero_right _ b t)
  exact matEq_trans (action D C B R A _ p b t)
    (matEq_vcatMat (matEq_trans (matAdd_congr_matEq (matEq_refl R p t) dz) (matAdd_zero_right _ p t))
      (matEq_vcatMat bz (matEq_refl _ p t)))

theorem eichler_fixes (H M R : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul (dual G E b p) A p b t) (zeroMat p t) p t) :
    let q := p+(b+p)
    let X := stack R A (zeroMat p t) p b t
    Γ ⊢[PRAAx] matEq (matMul (eichler G H E M p b) X q q t) X q t := by
  refine shear_fixes _ _ R ?_
  exact matEq_trans (matMul_congr_left A p b t (scaleMat_eq_mul_left _ _ p b))
    (matEq_trans (matMul_assoc _ _ A p p b t)
      (matEq_trans (matMul_congr_right _ p p t h) (matMul_zero_right p p t _)))

#print axioms eichler_action
#print axioms eichler_fixes

end LeanProofs.IPRA.Analysis.RationalSplitColumn
