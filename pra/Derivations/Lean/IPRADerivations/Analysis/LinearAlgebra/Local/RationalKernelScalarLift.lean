import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScalarIndex


/-! # Lifting a collision on an affine fiber

Only the difference has to lie in the kernel. Apply its integral
retraction and transport the recovered scalar multiple to the
ambient coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIntegralSplitting (head coords nullity construct subst_head subst_coords subst_nullity)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric inRegAlg)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalArgmin (rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P K D E a u v h W p m b T X Y : PTm n}
open RationalIntegralAdjugate (weight subst_weight)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalPrimeValuation (nonzero)
open RationalBlockTriangular (zeroMat)
open RationalIntegralSplitting (integral_coordinates)
open RationalCosetCode (code subst_code congruent witness subst_witness)

open RationalMatrixTraceAndProjectors (matSub matMul_sub_right)
open RationalBlockTriangular (matMul_zero_left)

def readColumn (P X b m : PTm n) := matMul (coords P b m) X (nullity P b m) m one

ipra_subst readColumn [subst_matMul,subst_coords,subst_nullity]

theorem read_integer (P b : PTm n) (ix : Γ ⊢[PRAAx] integerRect X m one) :
    Γ ⊢[PRAAx] integerRect (readColumn P X b m) (nullity P b m) one :=
  integer_mul (construct (Γ := Γ) P b m).andE₂.andE₂.andE₂.andE₁ ix

theorem lift_difference {S Z : PTm n}
    (kill : Γ ⊢[PRAAx] matEq (matMul P (matSub X Y m one) b m one) (zeroMat b one) b one)
    (iz : Γ ⊢[PRAAx] integerRect Z (nullity P b m) one)
    (eq : Γ ⊢[PRAAx] matEq (matSub (readColumn P X b m) (readColumn P Y b m) (nullity P b m) one)
      (matMul S Z (nullity P b m) (nullity P b m) one) (nullity P b m) one)
    (act : Γ ⊢[PRAAx] matEq (matMul W (head P b m) m m (nullity P b m))
      (matMul (head P b m) S m (nullity P b m) (nullity P b m)) m (nullity P b m)) :
    let V := matMul (head P b m) Z m (nullity P b m) one
    Γ ⊢[PRAAx] integerRect V m one ⋏ matEq (matMul P V b m one) (zeroMat b one) b one ⋏
      matEq (matSub X Y m one) (matMul W V m m one) m one := by
  intro V
  let K := head P b m
  let r := nullity P b m
  have h := construct (Γ := Γ) P b m
  have zeroK := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  refine .andI (integer_mul h.andE₂.andE₁ iz) (.andI ?_ ?_)
  · exact matEq_trans (matEq_symm (matMul_assoc P K Z b m r one))
      (matEq_trans (matMul_congr_left Z b r one zeroK) (matMul_zero_left _ _ _ _))
  have diff := matEq_trans (matMul_sub_right _ _ _ _ _ _) eq
  refine matEq_trans (matEq_symm (RationalIntegralSplitting.recover h kill))
    (matEq_trans (matMul_congr_right K m r one diff) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc K S Z m r r one))
    (matEq_trans (matMul_congr_left Z m r one (matEq_symm act)) (matMul_assoc W K Z m m r one))

#print axioms read_integer
#print axioms lift_difference

end LeanProofs.IPRA.Analysis.RationalBlockRank
