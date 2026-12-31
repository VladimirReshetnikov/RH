import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorGenerator
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCompressedRegular

/-! # Tensoring a lift of multiplication operators

A basis element of the new left factor acts unchanged. On the right
factor use the given lift. The rectangular projection and inclusion
are tensored with the identity on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq
  kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg isRatAlg subst_isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G c m E a F h k P J X B R : PTm n}

theorem tensor_lifts_action (s : Γ ⊢[PRAAx] isRatAlg G c m) (t : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one (m*h)) (rx : Γ ⊢[PRAAx] inRegAlg G c m X)
    (r : Γ ⊢[PRAAx] liftsAction E a P J h k B R) :
    Γ ⊢[PRAAx] liftsAction (tensorBasis G E m h) (simpleTensor c a m h)
      (matKron (identityMat m) P m m k h) (matKron (identityMat m) J m m h k)
      (m*h) (m*k) (matKron X B m m k k) (matKron X R m m h h) := by
  have alg := tensor_algebra s t pos
  refine .andI (tensor_generator_regular pos alg rx r.andE₁) (.andI ?_ ?_)
  · exact ipra_chain matEq_trans [matMul_matKron _ _ _ _ _ _ _ _ _ _,
      matKron_congr_matEq (matEq_trans (matMul_id_left _ _ _)
        (matEq_symm (matMul_id_right _ _ _))) r.andE₂.andE₁,
      matEq_symm (matMul_matKron _ _ _ _ _ _ _ _ _ _)]
  · exact ipra_chain matEq_trans [matMul_matKron _ _ _ _ _ _ _ _ _ _,
      matKron_congr_matEq (matEq_trans (matMul_id_right _ _ _)
        (matEq_symm (matMul_id_left _ _ _))) r.andE₂.andE₂,
      matEq_symm (matMul_matKron _ _ _ _ _ _ _ _ _ _)]

theorem tensor_has_lift (s : Γ ⊢[PRAAx] isRatAlg G c m) (t : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one (m*h)) (rx : Γ ⊢[PRAAx] inRegAlg G c m X)
    (f : Γ ⊢[PRAAx] hasActionLift E a P J h k B) :
    Γ ⊢[PRAAx] hasActionLift (tensorBasis G E m h) (simpleTensor c a m h)
      (matKron (identityMat m) P m m k h) (matKron (identityMat m) J m m h k)
      (m*h) (m*k) (matKron X B m m k k) := by
  unfold hasActionLift at f
  ipra_rcases f as ⟨r⟩ with [s,t,pos,rx] using [subst_liftsAction,subst_isRatAlg,subst_inRegAlg,
    subst_hasActionLift,subst_tensorBasis,subst_simpleTensor,subst_matKron,subst_identityMat]
  exact hasActionLift_of_lift (tensor_lifts_action s t pos rx r)

theorem tensor_lifts_basis (s : Γ ⊢[PRAAx] isRatAlg G c m) (t : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one (m*h)) (f : Γ ⊢[PRAAx] liftsBasis E a F P J h k) :
    Γ ⊢[PRAAx] liftsBasis (tensorBasis G E m h) (simpleTensor c a m h) (tensorBasis G F m k)
      (matKron (identityMat m) P m m k h) (matKron (identityMat m) J m m h k) (m*h) (m*k) := by
  unfold liftsBasis
  ipra_enter [hi] with [s,t,pos,f] using [subst_isRatAlg,subst_liftsBasis,subst_hasActionLift,
    subst_tensorBasis,subst_simpleTensor,subst_matKron,subst_identityMat,subst_entry]
  ipra_rw [tensorBasis_at (Syn.shift G) (Syn.shift F) hi] using [subst_hasActionLift]
  exact tensor_has_lift s t pos (regular_entry s (kron_quo_lt hi))
    (liftsBasis_at f (div_mod_at (lt_factor_right hi)).andE₂)

#print axioms tensor_lifts_action
#print axioms tensor_has_lift
#print axioms tensor_lifts_basis

end LeanProofs.IPRA.Analysis.RationalMetricGraph
