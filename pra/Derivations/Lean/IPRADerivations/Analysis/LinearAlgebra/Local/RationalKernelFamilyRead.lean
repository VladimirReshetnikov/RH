import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFamilyBound

/-! # Recover a scalar multiple for each pair of ambient columns

The hypothesis on the ambient constraint is equality of its values
on the two columns. This allows nonzero fibers. -/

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
open RationalCosetCode (Family subst_congruent)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

namespace KernelFamily

variable {F : KernelFamily} {x y i N j Q : PTm n}

theorem recover (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a u v h P)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hh : Γ ⊢[PRAAx] le one h)
    (hx : Γ ⊢[PRAAx] F.atInput x P W u v h) (hy : Γ ⊢[PRAAx] F.atInput y P W u v h)
    (same : Γ ⊢[PRAAx] F.family.equivalent N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    let X := inst2 F.ambient i x
    let Y := inst2 F.ambient i y
    let V := kernelLift P W u v h X Y
    let m := v*h
    let b := u*h
    (Γ ⊢[PRAAx] matEq (matMul P X b m one) (matMul P Y b m one) b one) →
    (Γ ⊢[PRAAx] integerRect V m one ⋏ matEq (matMul P V b m one) (zeroMat b one) b one ⋏
      matEq (matSub X Y m one) (matMul (blockMetric W v h) V m m one) m one) := by
  intro X Y V m b eq
  have c := Family.at_column same hi
  ipra_rw [matrix_at hx,width_at hx,point_at i hx,point_at i hy] at c using [subst_congruent]
  have kill := matEq_trans (RationalMatrixTraceAndProjectors.matMul_sub_right (Γ := Γ) P X Y b m one)
    (matEq_trans (RationalMatrixTraceAndProjectors.matSub_congr_matEq eq (matEq_refl _ b one))
      (RationalMatrixTraceAndProjectors.matSub_self _ b one))
  exact lift_difference kill c.andE₁ c.andE₂ (kernel_volume field hp hw hh).andE₂.andE₁

#print axioms recover

end KernelFamily
end LeanProofs.IPRA.Analysis.RationalBlockRank
