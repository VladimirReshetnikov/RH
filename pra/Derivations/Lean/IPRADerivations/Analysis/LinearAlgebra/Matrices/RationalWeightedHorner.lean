import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Evaluating a polynomial from its low end

Multiply each Horner prefix by the remaining power of the argument.
Advancing the exponent removes exactly one monomial. The two ends
are the full polynomial and its leading term, including in degree
zero. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right matMul_zero_left)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat scaleMat_eq_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d j : PTm n}

def weightedPrefix (F : PTm 2) (A m d y j : PTm n) :=
  matMul (scalarHorner F A m d y (succ (monus d j))) (power A m j) m m m

ipra_subst weightedPrefix [subst_matMul,subst_scalarHorner,subst_power]

theorem weightedPrefix_zero (F : PTm 2) (A m d y : PTm n) :
    Γ ⊢[PRAAx] matEq (weightedPrefix F A m d y zero) (scalarHorner F A m d y (succ d)) m m := by
  unfold weightedPrefix
  ipra_rw [monus_zero,power_zero] using [subst_matEq,subst_matMul,subst_scalarHorner]
  exact matMul_id_right _ _ _

theorem weightedPrefix_last (F : PTm 2) (A m d y : PTm n) :
    Γ ⊢[PRAAx] matEq (weightedPrefix F A m d y d)
      (scaleMat (inst2 F zero y) (power A m d) m m) m m := by
  unfold weightedPrefix
  ipra_rw [monus_self,scalarHorner_succ F A m y (zero_le d)]
    using [subst_matEq,subst_matMul,subst_scalarHorner]
  refine matEq_trans (matMul_congr_left _ m m m ?_) (matEq_symm (scaleMat_eq_mul_left _ _ _ _))
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_trans
    (matMul_congr_left A m m m (scalarHorner_zero F A m d y)) (matMul_zero_left _ _ _ _)))
    (matAdd_zero_right _ _ _)

theorem weightedPrefix_step (F : PTm 2) (A m y : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq (weightedPrefix F A m d y j)
      (matAdd (scaleMat (inst2 F (monus d j) y) (power A m j) m m)
        (weightedPrefix F A m d y (succ j)) m m) m m := by
  unfold weightedPrefix
  ipra_rw [scalarHorner_succ F A m y (Common.monus_le_self d j),power_succ,
    ← Common.monus_succ_of_lt hj] using [subst_matEq,subst_matMul,
      RationalBlockTriangular.subst_matAdd,subst_scalarHorner]
  exact matEq_trans (matMul_add_left _ _ _ _ _ _) (matAdd_congr_matEq
    (matEq_symm (scaleMat_eq_mul_left _ _ _ _)) (matMul_assoc _ _ _ _ _ _ _))

#print axioms weightedPrefix_zero
#print axioms weightedPrefix_last
#print axioms weightedPrefix_step

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
