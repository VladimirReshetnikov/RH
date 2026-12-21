import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralLevel

/-! # Transport between split frames with the same middle and lower blocks -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open RationalBlockTriangular (matAdd_comm subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (subst_rationalEq)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalGaussianEmbedding (subst_scalarOne)
open RationalIntegralBlocks (subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)

variable {M : PTm n}
open RationalBlockTriangular (subst_zeroMat matEq_vcatMat)
open RationalMetricPairing (subst_shiftLift)

open RationalSkew (subst_skew)

open RationalLocalInversion (scaleMat_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalMatrixTraceAndProjectors (matSub_eq_of_add)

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
  exact matSub_eq_of_add (matEq_symm sum) shift

#print axioms centre_carries

end LeanProofs.IPRA.Analysis.RationalSplitColumn
