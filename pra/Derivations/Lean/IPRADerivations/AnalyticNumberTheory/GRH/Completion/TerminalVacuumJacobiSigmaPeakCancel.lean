import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPhaseInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeZero

/-! All three factors relating sigma to the Jacobi series are units, so every sigma zero gives a zero of the shifted Jacobi series. -/

set_option autoImplicit false
set_option maxHeartbeats 770000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakCancel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiHermitianSection (factor_name)
open TerminalVacuumJacobiNamedPhaseAdd (name mulData)
open TerminalVacuumJacobiPointName (point_name)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaHalfScalar (restore_name restore_unit)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaName (candidateF candidateData twistedF twistedData twisted_name)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] crossEquivalent jF zeroF (jData (two*B) d (halfAddress B a) b) zero := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hP := order_positive _ hN
  have twisted : Γ ⊢[PRAAx] crossEquivalent twistedF zeroF (twistedData B d a b) zero := by
    unfold vanishes at hz
    ipra_name_ring with [hz,scalar_name d H hd,restore_name d H hd,restore_unit d H zero hd,
      factor_name _ d a b hN hd,inverse_name _ d a b hN hd,inverse_pair _ d a b hN hd,
      twisted_name B d a b hB hd] using [sigmaF,sigma,candidateF,candidateData]
  ipra_name_ring with [twisted,point_name _ d (halfAddress B a) b hN hd,
    name _ (gaugeIndex (two*B) b) hP,name _ (-(gaugeIndex (two*B) b)) hP,
    TerminalVacuumJacobiSigmaPhaseInverse.inverse _ zero (gaugeIndex (two*B) b) hP]
    using [twistedF,twistedData,jF,jData,mulData]

#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakCancel
