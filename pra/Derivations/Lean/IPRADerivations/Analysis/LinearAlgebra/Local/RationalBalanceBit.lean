import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedPair

/-! # Testing the balance inequality on an integral column -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def balancedBit (E d C X : PTm n) :=
  eqb (monus (pw (height X d) d) (pw C d * norm E d X)) zero

ipra_subst balancedBit [subst_eqb,subst_height,subst_norm]

theorem balancedBit_cases (E d C X : PTm n) :
    Γ ⊢[PRAAx] balancedBit E d C X ≐ zero ⋎ balancedBit E d C X ≐ one :=
  Common.eqb_zero_or_one _ _

theorem balancedBit_iff (E d C X : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (balancedBit E d C X ≐ one) (balanced E d C X) :=
  .andI (.impI (Common.eq_of_eqb Prf.hyp0)) (.impI (eqb_of_eq Prf.hyp0))

#print axioms subst_balancedBit
#print axioms balancedBit_cases
#print axioms balancedBit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
