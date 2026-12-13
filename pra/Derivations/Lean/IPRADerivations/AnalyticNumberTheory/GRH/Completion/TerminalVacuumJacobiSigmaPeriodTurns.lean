import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodFactor

/-! Two successive sigma phase indices differ from the index of
the combined translation by exactly −u y full turns. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodTurns

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (multiplication modulus)
open TerminalVacuumJacobiReferenceCharacteristic (sigmaExponent)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem turns (N : PTm n) (a b u v x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (sigmaIndex N a b u v + sigmaIndex N (displace N a u) (displace N b v) x y -
        sigmaIndex N a b (u+x) (v+y))
      (ZT.ofNat (phaseOrder N)*(-(u*y))) := by
  ipra_lc [sigmaIndex,sigmaExponent,displace,pairing,phaseOrder]

theorem phase_cocycle (N : PTm n) (a b u v x y : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF phaseF phaseF) phaseF
      (multiplyData phaseF phaseF (phase N a b u v)
        (phase N (displace N a u) (displace N b v) x y))
      (phase N a b (u+x) (v+y)) := by
  have hP := order_positive N hN
  let i := sigmaIndex N a b u v
  let j := sigmaIndex N (displace N a u) (displace N b v) x y
  exact cross_trans _ _ _ _ _ _ (multiplication _ i j hP)
    (modulus _ (i+j) _ (-(u*y)) hP (turns N a b u v x y))

#print axioms turns
#print axioms phase_cocycle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodTurns
