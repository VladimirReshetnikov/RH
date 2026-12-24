import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerFactor

/-! # Powers of an algebra element as columns

The exponent zero gives the chosen unit. At a successor the regular
matrix acts once on the preceding column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicAction (power_zero power_succ)
open RationalMatrixAlgebra (matEq matEq_of_eq matEq_symm matEq_trans matMul_congr_left
  matMul_id_left matMul_replace_left)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem powerValue_zero (E e d U : PTm n) :
    Γ ⊢[PRAAx] matEq (powerValue E e d U zero) e d one :=
  matEq_trans (matMul_congr_left e d d one (matEq_of_eq (power_zero (regRep E d U) d)))
    (matMul_id_left e d one)

theorem powerValue_succ (E e d U i : PTm n) :
    Γ ⊢[PRAAx] matEq (powerValue E e d U (succ i))
      (algMul E d U (powerValue E e d U i)) d one :=
  matEq_symm (matMul_replace_left e one
    (matEq_symm (matEq_of_eq (power_succ (regRep E d U) d i))))

#print axioms powerValue_zero
#print axioms powerValue_succ

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
