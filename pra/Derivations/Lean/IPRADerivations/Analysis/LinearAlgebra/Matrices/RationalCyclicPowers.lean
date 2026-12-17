import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Additive exponents and commuting products of rational matrix powers -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra

open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D X m : PTm n}

theorem power_add (A m i j : PTm n) :
    Γ ⊢[PRAAx] matEq (power A m (i+j)) (matMul (power A m i) (power A m j) m m m) m m := by
  ipra_binduct i using [subst_matEq,subst_matMul,subst_power]
  · ipra_rw [zero_add, power_zero] using [subst_matEq,subst_matMul,subst_power]
    exact matEq_symm (matMul_id_left _ _ _)
  · ipra_step [ih] using [subst_matEq,subst_matMul,subst_power]
    ipra_rw [succ_add, power_succ, power_succ] using [subst_matEq,subst_matMul,subst_power]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (matEq_symm (matMul_assoc _ _ _ _ _ _ _))

theorem interchange (A D : PTm n) (bc : Γ ⊢[PRAAx] commutes B C m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B m m m) (matMul C D m m m) m m m)
      (matMul (matMul A C m m m) (matMul B D m m m) m m m) m m := by
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans ?_
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
  exact matMul_congr_right _ _ _ _ (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ bc) (matMul_assoc _ _ _ _ _ _ _)))

theorem power_product (i : PTm n) (eq : Γ ⊢[PRAAx] matEq X (matMul A B m m m) m m)
    (ab : Γ ⊢[PRAAx] commutes A B m) :
    Γ ⊢[PRAAx] matEq (power X m i) (matMul (power A m i) (power B m i) m m m) m m := by
  ipra_binduct i using [subst_matEq,subst_matMul,subst_power]
  · ipra_rw [power_zero, power_zero, power_zero] using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_id_left _ _ _)
  · ipra_step [ih] with [eq,ab] using [subst_matEq,subst_matMul,subst_power,subst_commutes]
    ipra_rw [power_succ,power_succ,power_succ] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_congr_left _ _ _ _ eq) (matEq_trans (matMul_congr_right _ _ _ _ ih)
      (interchange _ _ (commute_power _ (flip ab))))

#print axioms power_add
#print axioms power_product

end LeanProofs.IPRA.Analysis.RationalCyclicAction
