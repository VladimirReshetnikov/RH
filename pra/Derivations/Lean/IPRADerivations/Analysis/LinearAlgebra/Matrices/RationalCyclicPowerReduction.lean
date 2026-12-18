import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicConjugation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicStride

/-! # Rational cyclic actions depend only on exponents modulo a period -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m N i j : PTm n}

theorem power_of_matEq (k : PTm n) (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] matEq (power A m k) (power B m k) m m := by
  ipra_binduct k using [subst_matEq,subst_power]
  · ipra_rw [power_zero,power_zero] using [subst_matEq]
    exact matEq_refl _ _ _
  · ipra_step [ih] with [h] using [subst_matEq,subst_power]
    ipra_rw [power_succ,power_succ] using [subst_matEq]
    exact matEq_trans (matMul_congr_left _ _ _ _ h) (matMul_congr_right _ _ _ _ ih)

theorem power_exchange (A m i j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (power A m i) m j) (power (power A m j) m i) m m := by
  refine matEq_trans (power_mul _ _ _ _) (matEq_trans ?_ (matEq_symm (power_mul _ _ _ _)))
  ipra_rw [mul_comm j i] using [subst_matEq,subst_power]
  exact matEq_refl _ _ _

theorem power_period (k : PTm n) (per : Γ ⊢[PRAAx] matEq (power A m N) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power (power A m k) m N) (identityMat m) m m :=
  matEq_trans (power_exchange _ _ _ _) (matEq_trans (power_mul _ _ _ _) (period_multiple _ per))

theorem power_rem (i : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (per : Γ ⊢[PRAAx] matEq (power A m N) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power A m i) (power A m (rem i N)) m m := by
  have q := (div_mod_at (x := i) (Common.pos_of_one_le hN)).andE₁
  have e := q.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine matEq_trans ?_ (matEq_trans (power_add A m (quo i N*N) (rem i N))
    (matEq_trans (matMul_congr_left _ _ _ _ (period_multiple _ per)) (matMul_id_left _ _ _)))
  exact matEq_of_eq (congrAp2 _ e (.eqRefl _))

theorem power_mod_eq (hN : Γ ⊢[PRAAx] le one N)
    (per : Γ ⊢[PRAAx] matEq (power A m N) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] rem i N ≐ rem j N) :
    Γ ⊢[PRAAx] matEq (power A m i) (power A m j) m m := by
  refine matEq_trans (power_rem i hN per) (matEq_trans ?_ (matEq_symm (power_rem j hN per)))
  ipra_rw [h] using [subst_matEq,subst_power]
  exact matEq_refl _ _ _

#print axioms power_of_matEq
#print axioms power_exchange
#print axioms power_period
#print axioms power_rem
#print axioms power_mod_eq

end LeanProofs.IPRA.Analysis.RationalCyclicAction
