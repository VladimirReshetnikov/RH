import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedPower
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral

/-! # The integral twisted action on individual columns -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerBasis integerRect integer_mul integer_regular)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d U : PTm n}

def twistedMatrix (E S d U : PTm n) := matMul (regRep E d U) S d d d

ipra_subst twistedMatrix

theorem twisted_integer (base : Γ ⊢[PRAAx] integerBasis E d)
    (is' : Γ ⊢[PRAAx] integerRect S d d) (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] integerRect (twistedMatrix E S d U) d d :=
  integer_mul (integer_regular base iu) is'

theorem twisted_action {X s : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matMul (twistedMatrix E S d U) X d d one)
      (scaleMat s X d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d U (matMul S X d d one)) (scaleMat s X d one) d one :=
  matEq_trans (matEq_symm (matMul_assoc (regRep E d U) S X d d d one)) eq

theorem twisted_apply (U j X : PTm n) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d) :
    Γ ⊢[PRAAx] matEq (matMul (power (twistedMatrix E S d U) d j) X d d one)
      (algMul E d (orbitProduct E e S d U j) (matMul (power S d j) X d d one)) d one :=
  matEq_trans (matMul_congr_left X d d one (twisted_power U j comm act))
    (matMul_assoc _ _ _ d d d one)

#print axioms subst_twistedMatrix

#print axioms twisted_integer
#print axioms twisted_action
#print axioms twisted_apply

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
