import IPRADerivations.Algebra.FiniteSeries.MonicShift
import IPRADerivations.Algebra.FiniteAlgebra.Monic.EvenVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGeneratorVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedRoot
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareRoot

/-! # A common monic algebra for a parameter and a quadratic extension

To obtain X^D = p u and γ² = X − 1 at once, prescribe γ^(2D)
using the lower terms of (γ² + 1)^D. Those are computed before
the relation is chosen, in an auxiliary packet of the same width. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftedVector (q p D u : PTm n) := MonicCoefficients.shiftedVector q p D u
ipra_subst shiftedVector [MonicCoefficients.subst_shiftedVector]

def shiftedRelation (q p D u : PTm n) := MonicCoefficients.shiftedRelation q p D u
ipra_subst shiftedRelation [MonicCoefficients.subst_shiftedRelation]

def shiftedParameter (q p D S u : PTm n) := MonicCoefficients.shiftedParameter q p D S u
ipra_subst shiftedParameter [MonicCoefficients.subst_shiftedParameter]

theorem shifted_relation_lt (q p D u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (shiftedRelation q p D u) (pw q (two*D)) :=
  MonicCoefficients.shifted_relation_lt q p D u hq

theorem monic_even_agreement (q D R S r s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q (two*D))) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) :
    Γ ⊢[PRAAx] evenAgreement q (two*D) R S r s (MonicBasis.basis q (two*D) one) (MonicBasis.basis q (two*D) one) D :=
  MonicCoefficients.monic_even_agreement q D R S r s hq hD hR hr

theorem shifted_parameter_power (q p D S u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) :
    let F := two*D
    let R := shiftedRelation q p D u
    Γ ⊢[PRAAx] coeffPower q F R S (shiftedParameter q p D S u) D ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F R S)) :=
  MonicCoefficients.shifted_parameter_power q p D S u hq hD

#print axioms shifted_relation_lt
#print axioms doubled_degree
#print axioms monic_even_agreement
#print axioms shifted_parameter_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
