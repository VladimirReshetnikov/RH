import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers

/-! # Regroup geometric sums into equal blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra


open RationalBlockTriangular
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_mul (U h s j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (power U h s) h j) (power U h (j*s)) h h := by
  ipra_binduct j using [subst_matEq,subst_power]
  · ipra_rw [zero_mul,power_zero,power_zero] using [subst_matEq,subst_power]
    exact matEq_refl _ _ _
  · ipra_step [ih] using [subst_matEq,subst_power]
    ipra_scope j sh _
    ipra_rw [power_succ,succ_mul,add_comm (j*sh s) (sh s)] using [subst_matEq,subst_power]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (matEq_symm (power_add _ _ _ _))

theorem orbit_add (U h j s : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitSum U h (j+s))
      (matAdd (orbitSum U h j) (matMul (orbitSum U h s) (power U h j) h h h) h h) h h := by
  ipra_binduct s using [subst_matEq,subst_orbitSum,subst_matAdd,subst_matMul,subst_power]
  · ipra_rw [add_zero,orbit_zero] using [subst_matEq,subst_matAdd,subst_matMul,subst_orbitSum]
    exact matEq_symm (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_left _ _ _ _))
      (matAdd_zero_right _ _ _))
  · ipra_step [ih] using [subst_matEq,subst_orbitSum,subst_matAdd,subst_matMul,subst_power]
    ipra_scope s sh Δ
    ipra_rw [add_succ,orbit_succ,orbit_succ] using [subst_matEq,subst_matAdd,subst_matMul,
      subst_orbitSum]
    have e := power_add (sh U) (sh h) s (sh j) (Γ := Δ)
    ipra_rw [add_comm s (sh j)] at e using [subst_matEq,subst_power]
    exact matEq_trans (matAdd_congr_matEq ih e) (matEq_trans (matAdd_assoc _ _ _ _ _)
      (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (matMul_add_left _ _ _ _ _ _))))

theorem orbit_stride (U h s j : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (orbitSum U h s) (orbitSum (power U h s) h j) h h h)
      (orbitSum U h (j*s)) h h := by
  ipra_binduct j using [subst_matEq,subst_matMul,subst_orbitSum,subst_power]
  · ipra_rw [zero_mul,orbit_zero,orbit_zero] using [subst_matEq,subst_matMul,subst_orbitSum]
    exact matMul_zero_right _ _ _ _
  · ipra_step [ih] using [subst_matEq,subst_matMul,subst_orbitSum,subst_power]
    ipra_rw [succ_mul,orbit_succ] using [subst_matEq,subst_matMul,subst_orbitSum]
    exact matEq_trans (matMul_add_right _ _ _ _ _ _)
      (matEq_trans (matAdd_congr_matEq ih (matMul_congr_right _ _ _ _ (power_mul _ _ _ _)))
        (matEq_symm (orbit_add _ _ _ _)))

#print axioms power_mul
#print axioms orbit_add
#print axioms orbit_stride

end LeanProofs.IPRA.Analysis.RationalCyclicAction
