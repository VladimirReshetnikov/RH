import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCorrectionSpan

/-! # Fixing a frame perpendicular to the generating columns

It suffices to test the expanded original columns once. Every
correction in their span then gives a transformation fixing the
same frame, independently of the two lists of residues. -/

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
open RationalMetricPairing (GramFamily shift_eq)
open RationalMatrixTraceAndProjectors (matSub_self)

variable {L P Q T N x y s r h u q : PTm n} {W : GramFamily}

theorem extended_perpendicular (N y : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul T
      (extend L (inst1 W.columns x) u (inst1 W.ambient x) (inst1 W.width x) h)
      s u (inst1 W.width x*h)) (zeroMat s (inst1 W.width x*h)) s (inst1 W.width x*h)) :
    Γ ⊢[PRAAx] matEq (matMul T (expanded W L u N h x y) s u (N*h)) (zeroMat s (N*h)) s (N*h) := by
  let d := inst1 W.ambient x
  let w := inst1 W.width x
  let X := inst1 W.columns x
  let C := W.coefficients N x y
  have e := matEq_trans (extend_congr L u h (GramFamily.span (Γ := Γ) W N x y))
    (matEq_symm (extend_product L X C u d w N h))
  exact matEq_trans (matMul_congr_right T s u (N*h) e)
    (matEq_trans (extend_compose T _ C s u w N h)
      (matEq_trans (matMul_congr_left _ s (w*h) (N*h) orth) (matMul_zero_left _ _ _ _)))

theorem expanded_fixed (M R : PTm n)
    (split : Γ ⊢[PRAAx] matEq (matAdd (transpose H u u) H u u) G u u)
    (ig : Γ ⊢[PRAAx] integerMatrix G u) (ih : Γ ⊢[PRAAx] integerMatrix H u)
    (recov : Γ ⊢[PRAAx] W.recovered N x y)
    (il : Γ ⊢[PRAAx] integerRect L u (inst1 W.ambient x*h))
    (orth : Γ ⊢[PRAAx] matEq (matMul (dual G T u s)
      (extend L (inst1 W.columns x) u (inst1 W.ambient x) (inst1 W.width x) h)
      s u (inst1 W.width x*h)) (zeroMat s (inst1 W.width x*h)) s (inst1 W.width x*h)) :
    Γ ⊢[PRAAx] fixed G H (expanded W L u N h x y) M R T (N*h) u s :=
  stabilizer M R split ig ih (extend_integer h il recov.andE₁) (extended_perpendicular N y orth)

#print axioms expanded_fixed

end LeanProofs.IPRA.Analysis.RationalSplitColumn
