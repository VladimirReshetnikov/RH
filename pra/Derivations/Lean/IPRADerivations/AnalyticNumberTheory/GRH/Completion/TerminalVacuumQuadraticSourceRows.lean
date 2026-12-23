import IPRADerivations.Analysis.Polynomials.Representation.RationalComponentRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRelativeGaussCoordinate

/-! Read a single stored quadratic coefficient table into the two
scalar operands used by the relative phase packet. The rows go from
highest to lowest cyclotomic power, with the basis coefficient first
and the rational constant second within each row. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSourceRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CharacterRootObservation (rootSample)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumRelativePhaseLabels (selected)
open TerminalVacuumQuadraticGaussBasis (radius)
open TerminalVacuumQuadraticCoordinate (sample matrixValue cap)
open TerminalVacuumRelativeGaussCoordinate (basis)
open TerminalVacuumCyclotomicPowers (generator)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Apply the original coordinate packet directly to the stored
two-component table, with both scalar shape checks discharged. -/
theorem source_packet (b d T k a p t : PTm n)
    (hk : Γ ⊢[PRAAx] le k (succ b)) (hd : Γ ⊢[PRAAx] lt one d)
    (cop : Γ ⊢[PRAAx] gcd (succ b) d ≐ one) (ha : Γ ⊢[PRAAx] lt a (succ b))
    (unitAct : Γ ⊢[PRAAx] gcd a (succ b) ≐ one) :
    let P := succ b
    let z := selected P d a
    let w := basis P d p z
    let G := constantRows T P
    let H := basisRows T P
    Γ ⊢[PRAAx] lt z (P*d) ⋏ gcd z (P*d) ≐ one ⋏
      rootSample p (P*d) (rem (d*z) (P*d)) ≐ generator p P a ⋏ w ≐ gaussSum d p ⋏
      distanceBounded (sample G H P k w a t) (matrixValue G H P k (gaussSum d p))
        (phi P*cap G H P (radius d)) (P*unit t) :=
  TerminalVacuumRelativeGaussCoordinate.phase_packet b d (constantRows T (succ b)) (basisRows T (succ b)) k a p t
    (component_shape _ _ _) (component_shape _ _ _) hk hd cop ha unitAct

#print axioms source_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSourceRows
