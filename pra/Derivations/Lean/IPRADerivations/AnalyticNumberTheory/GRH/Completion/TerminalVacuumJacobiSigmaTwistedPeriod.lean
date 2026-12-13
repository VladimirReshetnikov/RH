import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaJacobiPeriod

/-! The half-period shift and the gauge phase convert the Jacobi
characteristic into the sigma sign for every lattice translation. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaTwistedPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiLatticeLaw (displace multiplierIndex)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (name data mulData)
open TerminalVacuumJacobiSigmaCoordinates (gaugeIndex halfAddress sigmaIndex)
open TerminalVacuumJacobiSigmaJacobiPeriod (shifted_point)
open TerminalVacuumJacobiSigmaName (twistedF twistedData sigma_phase_product)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase (N : PTm n) (a b u v : ZT n) := data (phaseOrder N) (sigmaIndex N a b u v)

theorem twisted_period (B d : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF phaseF twistedF) twistedF
      (multiplyData phaseF twistedF (phase N a b u v) (twistedData B d a b))
      (twistedData B d (displace N a u) (displace N b v)) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hP := order_positive N hN
  have base := TerminalVacuumJacobiPointName.point_name N d (halfAddress B a) b hN hd
  have turn := sigma_phase_product B a b u v hB
  have point := shifted_point B d a b u v hB hd
  dsimp only at turn point
  ipra_name_ring with [base,turn,cross_symm _ _ _ _ point,
    name _ (gaugeIndex N (displace N b v)) hP,name _ (multiplierIndex N (halfAddress B a) b u v) hP,
    name _ (sigmaIndex N a b u v) hP,name _ (gaugeIndex N b) hP]
    using [twistedF,twistedData,phase,mulData,phaseF,jF,jData,N]

#print axioms twisted_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaTwistedPeriod
