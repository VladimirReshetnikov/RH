import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPolarInverse

/-! The balanced product of two translated sigma multipliers is
the square of the central multiplier. The radial terms in the auxiliary
argument cancel using its explicit reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarMultiplier

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiHermitianSection (factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (name)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaPolar (phases)
open TerminalVacuumJacobiSigmaPolarFactor (pairData pairF factors)
open TerminalVacuumJacobiSigmaPolarInverse (dualData dualF translated)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doubleF := multiplyF multiplierF multiplierF
def double (N d : PTm n) (a b u v : ZT n) :=
  multiplyData multiplierF multiplierF (multiplier N d a b u v) (multiplier N d a b u v)

theorem balanced (N d : PTm n) (a b r s u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent doubleF doubleF
      (multiplyData multiplierF multiplierF (multiplier N d (a+r) (b+s) u v) (multiplier N d (a-r) (b-s) u v))
      (double N d a b u v) := by
  have hP := order_positive N hN
  have src := factors N d a b r s hN hd
  have dst := translated N d a b r s u v hN hd
  have turn := phases N a b r s u v hN
  dsimp only at dst turn
  ipra_name_ring with [src,dst,turn,
    name _ (sigmaIndex N a b u v) hP,name _ (sigmaIndex N (a+r) (b+s) u v) hP,
    name _ (sigmaIndex N (a-r) (b-s) u v) hP,factor_name N d a b hN hd,
    factor_name N d (a+r) (b+s) hN hd,factor_name N d (a-r) (b-s) hN hd,
    factor_name N d r s hN hd,inverse_name N d r s hN hd,inverse_pair N d r s hN hd,
    inverse_name N d (displace N a u) (displace N b v) hN hd,
    inverse_name N d (displace N (a+r) u) (displace N (b+s) v) hN hd,
    inverse_name N d (displace N (a-r) u) (displace N (b-s) v) hN hd]
    using [doubleF,double,multiplierF,multiplier,phase,phaseF,pairData,pairF,dualData,dualF]

#print axioms balanced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarMultiplier
