import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSepticSquareResidue

/-! # The signed inert derivative test at three

At every positive precision the degree-eight packet with b = 2
supplies both its curve coefficient and the required residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing (septicThreeCoefficient)
open LeanProofs.IPRA.Algebra.FiniteSeries (primeSquareResidue)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open ModularArithmetic (primePowerInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_three_residue (k S : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let a := septicThreeCoefficient q D R S X (primePowerInverse p k (num 32)) k
    Γ ⊢[PRAAx] primeSquareResidue p k D (inertDerivative p k D R S a)
      (actionScalar q D R S two) := by
  intro p q D R X a
  have hq : Γ ⊢[PRAAx] le two q := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  have hD : Γ ⊢[PRAAx] le one D := le_trans Common.one_le_two inert_three_width
  have hR := weighted_root_lt q p D (pred q * primePowerInverse p k two)
    (le_trans Common.one_le_two hq) hD
  exact septic_square_residue_three k D R S a hk hD hR (inert_three_curve k S one hk).2.2

#print axioms inert_three_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
