import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodFactor

/-! Quasiperiodicity of the normalized unweighted sigma name,
including the return map. The law is valid at zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open TerminalVacuumJacobiHermitianSection (factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedPhaseAdd (name)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaName (candidateF candidateData twisted_name)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriodFactor
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase twisted_period)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sigma_period (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF sigmaF) sigmaF
      (multiplyData multiplierF sigmaF (multiplier N d a b u v) (sigma B d H a b))
      (sigma B d H (displace N a u) (displace N b v)) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have turn := twisted_period B d a b u v hB hd
  dsimp only at turn
  ipra_name_ring with [cross_symm _ _ _ _ turn,scalar_name d H hd,twisted_name B d a b hB hd,
    name _ (sigmaIndex N a b u v) (order_positive N hN),
    inverse_name N d (displace N a u) (displace N b v) hN hd,
    factor_name N d a b hN hd,inverse_name N d a b hN hd,inverse_pair N d a b hN hd]
    using [multiplierF,multiplier,phase,TerminalVacuumJacobiNamedLattice.phaseF,
      sigmaF,sigma,candidateF,candidateData,N]

theorem sigma_return (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF sigmaF) sigmaF
      (multiplyData multiplierF sigmaF (undo N d a b u v)
        (sigma B d H (displace N a u) (displace N b v))) (sigma B d H a b) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have step := sigma_period B d H a b u v hB hd
  dsimp only at step
  ipra_name_ring with [cross_symm _ _ _ _ step,multiplier_name N d a b u v hN hd,
    undo_name N d a b u v hN hd,multiplier_unit N d a b u v hN hd,sigma_name B d H a b hB hd] using [N]

#print axioms sigma_period
#print axioms sigma_return

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriod
