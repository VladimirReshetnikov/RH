import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerProducts

/-! # An explicit level move aligning a frame with a chosen lift -/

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
open RationalMetricPairing (shift_eq)
open RationalMatrixTraceAndProjectors (matSub_self)

variable {L P Q T N x y s r h u q : PTm n}

def fixed (G H E M R T p b s : PTm n) :=
  let q := p+(b+p)
  let U := eichler G H E M p b
  let Z := stack R T (zeroMat p s) p b s
  special (metric G p b) U (increment G H E M p b) M q ⋏
    matEq (matMul U Z q q s) Z q s

ipra_subst fixed [subst_eichler,subst_stack,subst_zeroMat,subst_special,
  subst_metric,subst_increment,subst_matEq,subst_matMul]

theorem stabilizer (M R : PTm n)
    (split : Γ ⊢[PRAAx] matEq (matAdd (transpose H b b) H b b) G b b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (ih : Γ ⊢[PRAAx] integerMatrix H b)
    (ie : Γ ⊢[PRAAx] integerRect E b p)
    (orth : Γ ⊢[PRAAx] matEq (matMul (dual G T b s) E s b p) (zeroMat s p) s p) :
    Γ ⊢[PRAAx] fixed G H E M R T p b s :=
  .andI (eichler_special M split ig ih ie)
    (eichler_fixes H M R (orthogonal_flip (transpose_sum split) orth))

theorem frame_products (X t : PTm n) (h : Γ ⊢[PRAAx] fixed G H E M R T p b s) :
    let q := p+(b+p)
    let Z := stack R T (zeroMat p s) p b s
    let D := dual (metric G p b) Z q s
    Γ ⊢[PRAAx] matEq (matMul D (matMul (eichler G H E M p b) X q q t) s q t)
      (matMul D X s q t) s t :=
  fixed_products X t h.andE₁.andE₂.andE₂.andE₂ h.andE₂

theorem move_lift (G H R : PTm n)
    (lift : Γ ⊢[PRAAx] matEq (matMul P E r b p) (matSub U V r p) r p)
    (left : Γ ⊢[PRAAx] matEq (matMul P A r b t) (matMul U (scaleMat (natCode M) J p t) r p t) r t)
    (right : Γ ⊢[PRAAx] matEq (matMul P B r b t) (matMul V (scaleMat (natCode M) J p t) r p t) r t) :
    let dim := p+(b+p)
    let R' := top G H E M R A J p b t
    let A' := shiftLift A E (scaleMat (natCode M) J p t) b p t
    Γ ⊢[PRAAx] matEq (matMul (eichler G H E M p b) (stack R A J p b t) dim dim t)
        (stack R' A' J p b t) dim t ⋏
      matEq (matMul P A' r b t) (matMul P B r b t) r t :=
  .andI (eichler_action _ _ _ _ _ _ _ _ _ _) (matEq_trans (shift_eq left lift) (matEq_symm right))

#print axioms stabilizer
#print axioms frame_products
#print axioms move_lift

end LeanProofs.IPRA.Analysis.RationalSplitColumn
