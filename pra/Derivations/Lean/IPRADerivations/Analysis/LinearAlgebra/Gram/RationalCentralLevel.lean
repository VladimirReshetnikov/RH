import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralIsometry

/-! # A central shear fixes the reference frame and lies in the level subgroup -/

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

open RationalSkew (skew subst_skew)

open RationalIntegralBlocks (integer_zero)
variable {s : PTm n}

def centreFixed (G C M R A p b s : PTm n) :=
  let q := p+(b+p)
  let Z := stack R A (zeroMat p s) p b s
  let U := centre C M p b
  special (metric G p b) U (delta (zeroMat p b) C (zeroMat b p) p b) M q ⋏
    matEq (matMul U Z q q s) Z q s

ipra_subst centreFixed [subst_stack,subst_zeroMat,subst_centre,subst_special,subst_metric,
  subst_delta,subst_matEq,subst_matMul]

theorem centre_fixed (G M R A b s : PTm n) (ic : Γ ⊢[PRAAx] integerRect C p p)
    (h : Γ ⊢[PRAAx] skew C p) :
    Γ ⊢[PRAAx] centreFixed G C M R A p b s := by
  have l := level (M := M) (integer_zero p b) ic (integer_zero b p)
  refine .andI (.andI l.andE₁ (.andI l.andE₂ (.andI (det_shear _ _ _ p b)
    (centre_unitary G M b h)))) ?_
  exact shear_fixes _ _ R (matEq_trans (matMul_congr_left A p b s (scale_empty _ p b))
    (matMul_zero_left p b s A))

#print axioms centre_fixed

end LeanProofs.IPRA.Analysis.RationalSplitColumn
