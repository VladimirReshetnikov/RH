import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers

/-! # Cancelling powers of a right inverse

If AB = I, moving A past its own powers exposes an adjacent AB.
This suffices to cancel any number of trailing factors B. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m : PTm n}

theorem power_mul_inverse (j : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (power A m j) (power B m j) m m m) (identityMat m) m m := by
  ipra_binduct j using [subst_matEq, subst_matMul, subst_power, subst_identityMat]
  · ipra_rw* [power_zero] using [subst_matEq, subst_matMul]
    exact matMul_id_left _ _ _
  · ipra_step [ih] with [h] using [subst_matEq, subst_matMul, subst_power, subst_identityMat]
    ipra_scope k sh Δ
    ipra_rw* [power_succ] using [subst_matEq, subst_matMul]
    have turn := commute_power k (A := sh A) (T := sh A) (m := sh m) (Γ := Δ) (matEq_refl _ _ _)
    exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ turn,
      matMul_replace_left _ _ (matMul_inverse_pair_right _ _ h), ih]

theorem power_add_mul_inverse (i j : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (power A m (i+j)) (power B m j) m m m) (power A m i) m m :=
  matEq_trans (matMul_congr_left (power B m j) m m m (power_add A m i j))
    (matMul_inverse_pair_right (power A m i) m (power_mul_inverse j h))

theorem power_mul_inverse_of_le {i j : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m)
    (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] matEq (matMul (power A m i) (power B m j) m m m) (power A m (monus i j)) m m := by
  have e : Γ ⊢[PRAAx] power A m i ≐ power A m (monus i j + j) := by
    ipra_congr_app power [.eqRefl A, .eqRefl m, (eq_add_of_le hj).eqTrans (add_comm _ _)] using [subst_power]
  exact matEq_trans (matMul_congr_left (power B m j) m m m (matEq_of_eq e))
    (power_add_mul_inverse (monus i j) j h)

#print axioms power_mul_inverse
#print axioms power_add_mul_inverse
#print axioms power_mul_inverse_of_le

end LeanProofs.IPRA.Analysis.RationalCyclicAction
