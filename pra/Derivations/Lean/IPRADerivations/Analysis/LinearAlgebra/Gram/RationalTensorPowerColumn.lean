import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorPrime
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGeneratorTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorStandardColumn

/-! # First columns in a tensor power basis

If D commutes with the lifted basis action, column i·k of D is
the i-th basis action on column zero. In a power basis, commutation
with the generator suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCommutingBasis (swap_action)
open RationalCyclicAction (commutes subst_commutes commute_congr commute_power commute_id)
open RationalKroneckerProduct (matKron_congr_matEq subst_matKron matKron_id)
open RationalMatrixAlgebra
open RationalMatrixValuation (leftTensor subst_leftTensor)
open RationalMetricGraph (tensor_column tensor_vectors leftTensor_power powerBasis)
open RationalRegularTransport (entry_power)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol subst_stdCol matMul_stdCol
  isRatAlg isRatAlg_rightUnit_at isRatAlg_leftUnit regRep_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E h k i X v : PTm n}

theorem leftTensor_first (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] le one k)
    (col : Γ ⊢[PRAAx] matEq (matMul X (stdCol h zero) h h one) (stdCol h i) h one) :
    Γ ⊢[PRAAx] matEq (matMul (leftTensor X h k) (stdCol (h*k) zero) (h*k) (h*k) one)
      (stdCol (h*k) (i*k)) (h*k) one := by
  have hh : Γ ⊢[PRAAx] lt zero h := lt_of_le_of_lt (zero_le _) hi
  have pos : Γ ⊢[PRAAx] lt zero (h*k) := Common.one_le_mul _ _ hh hk
  have first := tensor_column X (identityMat k) h k pos
  ipra_rw [quo_zero k,rem_zero k] at first using [subst_matEq,subst_matKron,subst_colOfMat]
  have std := matKron_stdCol hi (show Γ ⊢[PRAAx] lt zero k from hk)
  ipra_rw [add_zero] at std using [subst_matEq,subst_stdCol]
  have e := matEq_trans (matEq_symm (matMul_stdCol X h h zero hh)) col
  exact matEq_trans (matMul_stdCol _ _ _ _ pos) (matEq_trans first
    (matEq_trans (tensor_vectors e (matEq_refl (stdCol k zero) k one)) std))

theorem column_of_commutes (alg : Γ ⊢[PRAAx] isRatAlg E (stdCol h zero) h)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] le one k)
    (comm : Γ ⊢[PRAAx] commutes D (leftTensor (entry E i) h k) (h*k))
    (first : Γ ⊢[PRAAx] matEq (colOfMat D zero (h*k)) v (h*k) one) :
    Γ ⊢[PRAAx] matEq (colOfMat D (i*k) (h*k))
      (matMul (leftTensor (entry E i) h k) v (h*k) (h*k) one) (h*k) one := by
  have low := Order.mul_lt_mul_right hk hi
  have pos : Γ ⊢[PRAAx] lt zero (h*k) := lt_of_le_of_lt (zero_le _) low
  exact matEq_trans (matEq_symm (matMul_stdCol _ _ _ _ low))
    (swap_action comm (leftTensor_first hi hk (isRatAlg_rightUnit_at alg hi))
      (matEq_trans (matMul_stdCol _ _ _ _ pos) first))

theorem commutes_entry_of_generator (alg : Γ ⊢[PRAAx] isRatAlg E (stdCol h zero) h)
    (basis : Γ ⊢[PRAAx] powerBasis E h)
    (gen : Γ ⊢[PRAAx] commutes D (leftTensor (entry E one) h k) (h*k))
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] commutes D (leftTensor (entry E i) h k) (h*k) := by
  ipra_rcases lt_or_le one h as hd | small with [alg,basis,gen,hi]
  · exact commute_congr (matEq_trans (matKron_congr_matEq (entry_power alg basis hd hi)
      (matEq_refl (identityMat k) k k)) (matEq_symm (leftTensor_power _ _ _ _)))
      (commute_power i gen)
  · have hz := lt_of_le_of_lt (zero_le _) hi
    have unit := matEq_trans (matEq_symm (regRep_stdCol E h zero hz)) (isRatAlg_leftUnit alg)
    ipra_rw [Order.eq_zero_of_lt_one (le_trans hi small)] using
      [subst_commutes,subst_leftTensor,subst_entry]
    exact commute_congr (matEq_trans (matKron_congr_matEq unit (matEq_refl (identityMat k) k k))
      (matKron_id h k)) (commute_id D _)

#print axioms leftTensor_first
#print axioms column_of_commutes
#print axioms commutes_entry_of_generator

end LeanProofs.IPRA.Analysis.RationalTensorPower
