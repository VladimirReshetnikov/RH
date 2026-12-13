import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaTwistedPeriod

/-! The sigma multiplier is a signed phase times the ratio of the
two native Hermitian factors. Its reciprocal exchanges the radial
factors and reverses the phase. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (name_fast product_one)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData factor_name factor_apart inverseF inverseData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data name mulData)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplierF := multiplyF phaseF (multiplyF inverseF tF)

def multiplier (N d : PTm n) (a b u v : ZT n) :=
  multiplyData phaseF (multiplyF inverseF tF) (phase N a b u v)
    (multiplyData inverseF tF (inverseData N d (displace N a u) (displace N b v)) (factorData N d a b))

def undo (N d : PTm n) (a b u v : ZT n) :=
  multiplyData phaseF (multiplyF inverseF tF) (data (phaseOrder N) (-sigmaIndex N a b u v))
    (multiplyData inverseF tF (inverseData N d a b) (factorData N d (displace N a u) (displace N b v)))

theorem inverse_name (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN inverseF (inverseData N d a b) :=
  name_fast tF _ _ (factor_name N d a b hN hd) (factor_apart N d a b hN hd)

theorem inverse_pair (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF tF inverseF) oneF
      (multiplyData tF inverseF (factorData N d a b) (inverseData N d a b)) (factorData N d a b) :=
  product_one tF _ _ (factor_name N d a b hN hd) (factor_apart N d a b hN hd)

theorem multiplier_name (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN multiplierF (multiplier N d a b u v) :=
  multiply_fast _ _ _ _ (name _ _ (order_positive N hN))
    (multiply_fast _ _ _ _ (inverse_name _ _ _ _ hN hd) (factor_name _ _ _ _ hN hd))

theorem undo_name (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN multiplierF (undo N d a b u v) :=
  multiply_fast _ _ _ _ (name _ _ (order_positive N hN))
    (multiply_fast _ _ _ _ (inverse_name _ _ _ _ hN hd) (factor_name _ _ _ _ hN hd))

theorem multiplier_unit (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF multiplierF) oneF
      (multiplyData multiplierF multiplierF (multiplier N d a b u v) (undo N d a b u v)) zero := by
  let x := displace N a u
  let y := displace N b v
  let i := sigmaIndex N a b u v
  have hP := order_positive N hN
  have gate := TerminalVacuumJacobiSigmaPhaseInverse.inverse _ zero i hP
  ipra_name_ring with [name _ i hP,name _ (-i) hP,gate,
    factor_name N d a b hN hd,inverse_name N d a b hN hd,inverse_pair N d a b hN hd,
    factor_name N d x y hN hd,inverse_name N d x y hN hd,inverse_pair N d x y hN hd]
    using [multiplierF,multiplier,undo,mulData,phase,phaseF,x,y,i]

#print axioms inverse_name
#print axioms inverse_pair
#print axioms multiplier_name
#print axioms undo_name
#print axioms multiplier_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodFactor
