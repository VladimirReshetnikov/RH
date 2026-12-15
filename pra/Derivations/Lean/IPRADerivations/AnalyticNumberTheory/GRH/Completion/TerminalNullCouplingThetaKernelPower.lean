import IPRADerivations.Algebra.FiniteSeries.GeneratorProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectUnit

/-! The projection to width I and modulus p kills the I-th power of
the generator. At full width the defining relation supplies the factor p. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open HeckeColengthResidueSums (scalarVector)
open TerminalRowMultiplicity (digitRows)

export LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_outside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_generator_power (p Q D I R S U : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hdvd : Γ ⊢[PRAAx] dvd p Q)
    (hI : Γ ⊢[PRAAx] le I D) (hD : Γ ⊢[PRAAx] le two D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] monicPower Q D R S (MonicBasis.basis Q D one) D ≐ scalarVector Q D p U) :
    Γ ⊢[PRAAx] scalarVector p I one (monicPower Q D R S (MonicBasis.basis Q D one) I) ≐
      digitRows p I zero := by
  exact (project_body _ _ _).eqSymm.eqTrans
    (MonicCoefficients.project_generator_power p Q D I R S U hp hQ hdvd hI hD hR root)

#print axioms project_generator_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
