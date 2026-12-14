import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDistribute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorQuotient

/-! The coefficient 1/2 of the ramified quadratic correction.
Doubling the computed half returns the reduced input. Products and powers
in the monic quotient already have reduced coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open ModularArithmetic (halfUnit subst_halfUnit twice_half_mod odd_power)
open HeckeColengthResidueAdd (sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfVector (q F A : PTm n) := scalarVector q F (halfUnit q) A
ipra_subst halfVector [subst_scalarVector,subst_halfUnit]

theorem twice_half_vector (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] scalarVector q F two (halfVector q F A) ≐ scalarVector q F one A :=
  (scalar_vector_multiply q F two (halfUnit q) A hq).eqTrans
    (scalar_residue_congr _ _ _ _ _ hq (twice_half_mod q hq odd))

theorem add_halves (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] sumVector q F (halfVector q F A) (halfVector q F A) ≐ scalarVector q F one A := by
  have e : Γ ⊢[PRAAx] halfUnit q + halfUnit q ≐ two * halfUnit q := by ipra_ring
  exact (scalar_add_vec q F (halfUnit q) (halfUnit q) A hq).eqSymm.eqTrans
    (scalar_residue_congr _ _ _ _ _ hq ((congrAp2 remF e (.eqRefl _)).eqTrans (twice_half_mod q hq odd)))

theorem add_half_products (p k F R S A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    let q := pw p k
    let x := monicMul q F R S A B
    Γ ⊢[PRAAx] sumVector q F (halfVector q F x) (halfVector q F x) ≐ x :=
  (add_halves _ _ _ (pw_one_le hp k) (odd_power p k odd)).eqTrans
    (one_product _ _ _ _ _ _ (pw_one_le hp k))

theorem add_half_powers (q F R S X i : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let x := monicPower q F R S X i
    Γ ⊢[PRAAx] sumVector q F (halfVector q F x) (halfVector q F x) ≐ x :=
  (add_halves _ _ _ (le_trans Common.one_le_two hq) odd).eqTrans
    (monic_power_reduced _ _ _ _ _ _ hq hF hR)

#print axioms subst_halfVector
#print axioms twice_half_vector
#print axioms add_halves
#print axioms add_half_products
#print axioms add_half_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
