import IPRADerivations.Algebra.FiniteSeries.MonicFactorization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

/-! Absorb the scalar p into the factor X^I when X^D = pU and UV = 1.
The unit in a packed quotient acts by reducing the input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (MonicCoefficients)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_unit_action (Q D R S H : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D)) :
    Γ ⊢[PRAAx] monicMul Q D R S (unit (monicPacket Q D R S)) H ≐ scalarVector Q D one H :=
  MonicCoefficients.monic_unit_action Q D R S H hQ hD hR

def kernelScale (Q D R S I X V H : PTm n) := MonicCoefficients.kernelScale Q D R S I X V H
ipra_subst kernelScale [MonicCoefficients.subst_kernelScale]

/-- The factorization also covers I = 0 and I = D, with arbitrary H. -/
theorem kernel_scale (Q D R S p I X U V H : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (leID : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] monicPower Q D R S X D ≐ scalarVector Q D p U)
    (inverse : Γ ⊢[PRAAx] monicMul Q D R S U V ≐ unit (monicPacket Q D R S)) :
    Γ ⊢[PRAAx] scalarVector Q D p H ≐
      monicMul Q D R S (monicPower Q D R S X I) (kernelScale Q D R S I X V H) :=
  MonicCoefficients.kernel_scale Q D R S p I X U V H hQ hD hR leID root inverse

#print axioms monic_unit_action
#print axioms subst_kernelScale
#print axioms kernel_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
