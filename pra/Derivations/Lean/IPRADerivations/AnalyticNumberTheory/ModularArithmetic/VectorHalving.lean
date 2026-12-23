import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.Core.Tactic

/-! # Dividing a residue vector by four at an odd modulus -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quarterVector (q D A : PTm n) :=
  scalarVector q D (halfUnit q * halfUnit q) A

ipra_subst quarterVector [subst_scalarVector,subst_halfUnit]

theorem four_times_quarter (q D A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] scalarVector q D two (scalarVector q D two (quarterVector q D A)) ≐
      scalarVector q D one A := by
  refine (scalar_vector_multiply q D two two _ hq).eqTrans
    ((scalar_vector_multiply q D (two*two) _ A hq).eqTrans
      (scalar_residue_congr q D _ one A hq ?_))
  refine .eqTrans ?_ ((twice_half_mul q (two*halfUnit q) hq odd).eqTrans
    (twice_half_mod q hq odd))
  exact rem_of_eq (by ipra_ring)

#print axioms four_times_quarter

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
