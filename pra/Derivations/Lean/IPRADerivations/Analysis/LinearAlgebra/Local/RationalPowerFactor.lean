import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Factoring a positive power in integral coordinates

Apply powers of the regular matrix of U to the identity column.
At each positive exponent the preceding column gives an integral
factor for multiplication by U. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicAction (power subst_power power_succ)
open RationalIntegralBlocks (integerBasis integerRect integer_mul integer_power integer_regular)
open RationalMatrixAlgebra (matEq matEq_of_eq matEq_symm matMul_replace_left)
open RationalStarAlgebraTraceForm (algMul algCoords subst_algCoords regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d U k : PTm n}

def powerValue (E e d U k : PTm n) := algCoords (power (regRep E d U) d k) e d
def powerFactor (E e d U k : PTm n) := powerValue E e d U (pred k)

ipra_subst powerValue [subst_algCoords,subst_power,subst_regRep]
ipra_subst powerFactor [subst_powerValue,PTm.subst_pred]

theorem integer_powerValue (k : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] integerRect (powerValue E e d U k) d one :=
  integer_mul (integer_power k (integer_regular base iu)) ie

theorem integer_powerFactor (k : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] integerRect (powerFactor E e d U k) d one :=
  integer_powerValue (pred k) base ie iu

theorem power_factor (E e d U : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] matEq (algMul E d U (powerFactor E e d U k)) (powerValue E e d U k) d one := by
  have h : Γ ⊢[PRAAx] power (regRep E d U) d k ≐ power (regRep E d U) d (succ (pred k)) := by
    ipra_rw [← Common.pos_of_one_le hk] using [subst_power]
  exact matMul_replace_left e one (matEq_symm (matEq_of_eq (h.eqTrans (power_succ _ _ _))))

#print axioms subst_powerValue
#print axioms subst_powerFactor
#print axioms integer_powerValue
#print axioms integer_powerFactor
#print axioms power_factor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
