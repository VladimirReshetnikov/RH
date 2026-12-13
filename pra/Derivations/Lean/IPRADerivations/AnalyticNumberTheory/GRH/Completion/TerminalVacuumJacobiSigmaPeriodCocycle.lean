import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodTurns

/-! The native multipliers satisfy the exact cocycle law on the
whole lattice. The intermediate Gaussian cancels independently of
the value of sigma. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodCocycle

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl)
open TerminalVacuumJacobiHermitianSection (factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedPhaseAdd (name)
open TerminalVacuumJacobiSigmaCoordinates (sigmaIndex)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier inverse_pair inverse_name)
open TerminalVacuumJacobiSigmaPeriodTurns (phase_cocycle)
open TerminalVacuumJacobiSigmaTwistedPeriod (phase)
open TerminalVacuumJacobiSummand (order_positive)
open private inverse_eq from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSignedCongr

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compose (N : PTm n) (a u x : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (displace N (displace N a u) x) (displace N a (u+x)) := by
  ipra_lc [displace]

theorem cocycle (N d : PTm n) (a b u v x y : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF multiplierF) multiplierF
      (multiplyData multiplierF multiplierF (multiplier N d a b u v)
        (multiplier N d (displace N a u) (displace N b v) x y))
      (multiplier N d a b (u+x) (v+y)) := by
  let r := displace N a u
  let s := displace N b v
  let p := displace N r x
  let q := displace N s y
  have last := inverse_name N d p q hN hd
  have eq := inverse_eq (Γ := Γ) N d p q _ _ (compose N a u x) (compose N b v y)
  have same := cross_data_congr _ _ _ _ _ _ (.eqRefl _) eq (cross_refl _ _ last)
  have hP := order_positive N hN
  have turn := phase_cocycle N a b u v x y hN
  ipra_name_ring with [same,turn,name _ (sigmaIndex N a b u v) hP,
    name _ (sigmaIndex N r s x y) hP,name _ (sigmaIndex N a b (u+x) (v+y)) hP,
    factor_name N d a b hN hd,inverse_name N d r s hN hd,
    factor_name N d r s hN hd,inverse_pair N d r s hN hd]
    using [multiplierF,multiplier,phase,TerminalVacuumJacobiNamedLattice.phaseF,p,q,r,s]

#print axioms compose
#print axioms cocycle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeriodCocycle
