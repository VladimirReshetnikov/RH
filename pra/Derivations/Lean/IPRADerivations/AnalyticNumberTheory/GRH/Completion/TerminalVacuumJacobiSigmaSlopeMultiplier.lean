import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianOrigin

/-! The actual lattice slope equals the original multiplier at
zero, on every positive mesh. The denominator-one inverse and
the parity sign are independent of the choice of mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeMultiplier

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data)
open TerminalVacuumJacobiSigmaPeriodAngle (turn_equiv)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier)
open TerminalVacuumJacobiSigmaPeriodNorm (inverse_equiv)
open TerminalVacuumJacobiSigmaPeriodSign (signBit angle)
open TerminalVacuumJacobiSigmaReducedPeriod (reduced reduced_equiv)
open TerminalVacuumJacobiSigmaSlopeValue (valueF value)
open TerminalVacuumPeriodPhase (pairing)
open private factor_origin from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianOrigin

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem at_zero (N d : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent valueF multiplierF (value d u v) (multiplier N d o o u v) := by
  have sign := turn_equiv two (two*N) (ZT.ofNat (signBit u v)) (angle N o o u v)
    (Common.one_le_two (Γ := Γ)) (Common.one_le_mul _ _ Common.one_le_two hN)
    (by ipra_lc [angle,pairing])
  have inv := inverse_equiv one N d u v (displace N o u) (displace N o v) (le_refl _) hN hd
    (by ipra_lc [displace]) (by ipra_lc [displace])
  refine cross_trans _ _ _ _ _ _ ?_ (reduced_equiv N d o o u v hN hd)
  ipra_name_ring with [sign,inv,factor_origin N d zero hN hd] using [valueF,value,multiplierF,reduced,phaseF]

#print axioms at_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeMultiplier
