import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeQuotient

/-! Multiply the relative lattice quotient by the ratio of
Hermitian factors. The result involves only the origin quotient,
its local factor and the residual rotation. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open TerminalVacuumJacobiHermitianSection (factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (name mulData)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaPeriodSign (signBit phase_split)
open TerminalVacuumJacobiSigmaPhaseInverse (inverse)
open TerminalVacuumJacobiSigmaSlopePhase (spin)
open TerminalVacuumJacobiSigmaSlopeProduct (innerF inner)
open TerminalVacuumJacobiSigmaSlopeQuotient (relativeF relative shifted_quotient)
open TerminalVacuumJacobiSigmaSlopeRate (targetF target)
open TerminalVacuumJacobiSigmaSlopeValue (dualF dual)
open TerminalVacuumJacobiSigmaSlopeWeight (weightF weight)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotient_name)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted (m d H : PTm n) (a b u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size a b)) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF weightF relativeF) targetF
      (multiplyData weightF relativeF (weight (two*m) d a b u v) (relative m d H a b u v))
      (target m d H a b u v) := by
  let N := two*m
  let x := displace N a u
  let y := displace N b v
  let i := ZT.ofNat (signBit u v)
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have hP := Common.one_le_mul _ _ Common.one_le_two hN
  have phase := phase_split N a b u v hN
  have move := shifted_quotient m d H a b u v hm hd step
  ipra_name_ring with [move,cross_symm _ _ _ _ phase,
    quotient_name m d H a b hm hd step,
    name _ i Common.one_le_two,name _ (-i) Common.one_le_two,inverse two zero i Common.one_le_two,
    name _ (-pairing a b u v) hP,factor_name N d a b hN hd,
    factor_name N d x y hN hd,inverse_name N d x y hN hd,inverse_pair N d x y hN hd,
    factor_name one d u v (le_refl _) hd,inverse_name one d u v (le_refl _) hd,
    inverse_pair one d u v (le_refl _) hd]
    using [weightF,weight,relativeF,relative,dualF,dual,targetF,target,innerF,inner,spin,
      multiplierF,multiplier,mulData,phaseF,N,x,y,i]

#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeIdentity
