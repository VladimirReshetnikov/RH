import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodSign

/-! The transport program can evaluate its phase at order 2N
using only one parity bit and the signed Riemann pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReducedPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData factor_name inverseF inverseData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier inverse_name)
open TerminalVacuumJacobiSigmaPeriodSign (angle reduced_phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reduced (N d : PTm n) (a b u v : ZT n) :=
  multiplyData phaseF (multiplyF inverseF tF) (data (two*N) (angle N a b u v))
    (multiplyData inverseF tF (inverseData N d (displace N a u) (displace N b v)) (factorData N d a b))

theorem reduced_equiv (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent multiplierF multiplierF
      (reduced N d a b u v) (multiplier N d a b u v) := by
  ipra_name_ring with [reduced_phase N a b u v hN,factor_name N d a b hN hd,
    inverse_name N d (displace N a u) (displace N b v) hN hd] using [reduced,multiplierF,multiplier]

theorem reduced_period (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF sigmaF) sigmaF
      (multiplyData multiplierF sigmaF (reduced N d a b u v) (sigma B d H a b))
      (sigma B d H (displace N a u) (displace N b v)) := by
  intro N
  have eq := reduced_equiv N d a b u v (Common.one_le_mul _ _ Common.one_le_two hB) hd
  refine cross_trans _ _ _ _ _ _ ?_ (sigma_period B d H a b u v hB hd)
  ipra_name_ring with [eq,sigma_name B d H a b hB hd] using [N]

#print axioms reduced_equiv
#print axioms reduced_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReducedPeriod
