import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReducedPeriod

/-! The explicit inverse multiplier is itself the multiplier for
the opposite translation at the translated vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReversePeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl)
open TerminalVacuumJacobiHermitianSection (factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedPhaseAdd (modulus)
open TerminalVacuumJacobiReferenceCharacteristic (sigmaExponent)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier undo inverse_name)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)
open private inverse_eq from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSignedCongr

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_turn (N : PTm n) (a b u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (sigmaIndex N (displace N a u) (displace N b v) (-u) (-v) - (-sigmaIndex N a b u v))
      (ZT.ofNat (phaseOrder N)*(u*v)) := by
  ipra_lc [sigmaIndex,sigmaExponent,pairing,phaseOrder,displace]

theorem reverse_multiplier (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent multiplierF multiplierF
      (multiplier N d (displace N a u) (displace N b v) (-u) (-v)) (undo N d a b u v) := by
  let r := displace N a u
  let s := displace N b v
  have turn := modulus _ _ _ _ (order_positive N hN) (reverse_turn N a b u v)
  have same := inverse_eq (Γ := Γ) N d (displace N r (-u)) (displace N s (-v)) a b
    (by ipra_lc [r,displace]) (by ipra_lc [s,displace])
  have eq := cross_data_congr _ _ _ _ _ _ same.eqSymm (.eqRefl _)
    (cross_refl _ _ (inverse_name N d a b hN hd))
  ipra_name_ring with [eq,turn,factor_name N d r s hN hd]
    using [multiplierF,multiplier,undo,phase,TerminalVacuumJacobiNamedLattice.phaseF,r,s]

#print axioms reverse_turn
#print axioms reverse_multiplier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReversePeriod
