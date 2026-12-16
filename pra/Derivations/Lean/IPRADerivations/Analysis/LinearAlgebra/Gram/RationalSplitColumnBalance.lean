import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Additive cancellation for a quadratic change of coordinates -/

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

open private matSub_add_cancel from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

theorem exchange (A B C D b t : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B b t) (matAdd C D b t) b t)
      (matAdd (matAdd A C b t) (matAdd B D b t) b t) b t := by
  have e := matEq_trans (matEq_symm (matAdd_assoc (Γ := Γ) B C D b t))
    (matEq_trans (matAdd_congr_matEq (matAdd_comm B C b t) (matEq_refl D b t))
      (matAdd_assoc C B D b t))
  exact matEq_trans (matAdd_assoc A B _ b t)
    (matEq_trans (matAdd_congr_matEq (matEq_refl A b t) e) (matEq_symm (matAdd_assoc A C _ b t)))

theorem cancel_right (h : Γ ⊢[PRAAx] matEq (matAdd A S b t) (matAdd B S b t) b t) :
    Γ ⊢[PRAAx] matEq A B b t :=
  matEq_trans (matEq_symm (matSub_add_cancel A S b t))
    (matEq_trans (matSub_congr_matEq h (matEq_refl S b t)) (matSub_add_cancel B S b t))

/-- The two linear changes restore the loss in the quadratic term
whenever their subtracted parts sum to the quadratic correction. -/
theorem restore (X A B C D : PTm n) (h : Γ ⊢[PRAAx] matEq (matAdd B D t t) S t t) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd (matSub A B t t) (matSub C D t t) t t)
      (matSub (matSub X A t t) (matSub C S t t) t t) t t) X t t := by
  let Z := matSub (matSub X A t t) (matSub C S t t) t t
  let W := matAdd (matSub A B t t) (matSub C D t t) t t
  have w := matEq_trans (matAdd_congr_matEq (matEq_refl W t t) (matEq_symm h))
    (matEq_trans (exchange _ _ B D t t)
      (matAdd_congr_matEq (matAdd_sub_cancel A B t t) (matAdd_sub_cancel C D t t)))
  have z := matEq_trans (matAdd_assoc (Γ := Γ) Z (matSub C S t t) A t t)
    (matAdd_congr_matEq (matEq_refl Z t t) (matAdd_comm _ _ t t))
  have total := matEq_trans (matEq_symm z)
    (matEq_trans (matAdd_congr_matEq (matAdd_sub_cancel _ _ t t) (matEq_refl A t t))
      (matAdd_sub_cancel X A t t))
  have plus := matEq_trans (matAdd_congr_matEq (matEq_refl (Γ := Γ) A t t)
      (matEq_symm (matAdd_sub_cancel C S t t))) (matEq_symm (matAdd_assoc A _ S t t))
  refine cancel_right (S := S) ?_
  exact matEq_trans (matAdd_congr_matEq (matAdd_comm W Z t t) (matEq_refl S t t))
    (matEq_trans (matAdd_assoc Z W S t t)
      (matEq_trans (matAdd_congr_matEq (matEq_refl Z t t) (matEq_trans w plus))
        (matEq_trans (matEq_symm (matAdd_assoc Z _ S t t))
          (matAdd_congr_matEq total (matEq_refl S t t)))))

#print axioms restore

end LeanProofs.IPRA.Analysis.RationalSplitColumn
