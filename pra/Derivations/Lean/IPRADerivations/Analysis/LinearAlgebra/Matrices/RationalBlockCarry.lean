import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers

/-! # Composition of matrix actions with a carry

In a block shift the coefficient matrix X acts first. A wrap through
the last block then multiplies by B. Two such actions have the same
composite whenever the matrices commute and the total carry agrees. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalBlockCarry

open_ipra
open RationalCyclicAction (power subst_power power_zero power_succ power_add
  commutes commute_power interchange)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {B X Y h a b c d : PTm n}

def factor (B X h a : PTm n) := matMul (power B h a) X h h h

ipra_subst factor [subst_matMul,subst_power]

theorem factor_zero (B X h : PTm n) :
    Γ ⊢[PRAAx] matEq (factor B X h zero) X h h := by
  unfold factor
  ipra_rw [power_zero] using [subst_matEq,subst_matMul]
  exact matMul_id_left _ _ _

theorem factor_one (B X h : PTm n) :
    Γ ⊢[PRAAx] matEq (factor B X h one) (matMul B X h h h) h h := by
  unfold factor
  ipra_rw [power_succ,power_zero] using [subst_matEq,subst_matMul]
  exact matMul_congr_left _ _ _ _ (matMul_id_right _ _ _)

theorem compose (Y a b : PTm n) (xb : Γ ⊢[PRAAx] commutes X B h) :
    Γ ⊢[PRAAx] matEq (matMul (factor B X h a) (factor B Y h b) h h h)
      (factor B (matMul X Y h h h) h (a+b)) h h :=
  matEq_trans (interchange _ _ (commute_power b xb))
    (matMul_congr_left _ _ _ _ (matEq_symm (power_add B h a b)))

theorem swap (xy : Γ ⊢[PRAAx] commutes X Y h) (xb : Γ ⊢[PRAAx] commutes X B h)
    (yb : Γ ⊢[PRAAx] commutes Y B h) (e : Γ ⊢[PRAAx] a+b ≐ c+d) :
    Γ ⊢[PRAAx] matEq (matMul (factor B X h a) (factor B Y h b) h h h)
      (matMul (factor B Y h c) (factor B X h d) h h h) h h := by
  refine matEq_trans (compose Y a b xb) (matEq_trans ?_ (matEq_symm (compose X c d yb)))
  ipra_rw [e] using [subst_matEq,subst_factor]
  exact matMul_congr_right _ _ _ _ xy

#print axioms subst_factor
#print axioms factor_zero
#print axioms factor_one
#print axioms compose
#print axioms swap

end LeanProofs.IPRA.Analysis.RationalBlockCarry
