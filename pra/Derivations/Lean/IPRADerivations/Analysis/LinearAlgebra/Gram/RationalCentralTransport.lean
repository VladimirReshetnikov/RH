import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralLevel

/-! # Transport between split frames with the same middle and lower blocks -/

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

open RationalLocalInversion (scaleMat_congr_matEq)
open RationalDivision (rationalEq_refl)
open private matSub_add_cancel from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

def carries (C M R S A J p b t : PTm n) :=
  let q := p+(b+p)
  matEq (matMul (centre C M p b) (stack R A J p b t) q q t) (stack S A J p b t) q t

ipra_subst carries [subst_centre,subst_matEq,subst_matMul,subst_stack]

theorem centre_carries (A b : PTm n)
    (diff : Γ ⊢[PRAAx] matEq (matSub R S p t) (scaleMat (natCode M) X p t) p t)
    (eq : Γ ⊢[PRAAx] matEq (matMul C J p p t) X p t) :
    Γ ⊢[PRAAx] carries C M R S A J p b t := by
  have shift := matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) eq) (matEq_symm diff)
  have sum := matEq_trans (matAdd_comm (Γ := Γ) S (matSub R S p t) p t) (matAdd_sub_cancel R S p t)
  refine matEq_trans (centre_action C M R A J p b t) (matEq_vcatMat ?_ (matEq_refl _ (b+p) t))
  exact matEq_trans (matSub_congr_matEq (matEq_symm sum) shift) (matSub_add_cancel S _ p t)

#print axioms centre_carries

end LeanProofs.IPRA.Analysis.RationalSplitColumn
