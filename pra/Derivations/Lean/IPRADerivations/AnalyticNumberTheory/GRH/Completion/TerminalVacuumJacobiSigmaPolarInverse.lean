import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPolarFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriodNorm

/-! Polarization for reciprocal Gaussian names. The equality
is obtained by cancellation against the corresponding direct factors. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarInverse

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiHermitianSection (factor_name inverseF inverseData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaPeriodNorm (inverse_equiv)
open TerminalVacuumJacobiSigmaPolarFactor (pairData pairF factors)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev dualF := multiplyF inverseF inverseF
def dualData (N d : PTm n) (a b r s : ZT n) :=
  multiplyData inverseF inverseF (inverseData N d a b) (inverseData N d r s)

theorem inverses (N d : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent dualF (multiplyF dualF dualF)
      (dualData N d (a+r) (b+s) (a-r) (b-s))
      (multiplyData dualF dualF (dualData N d a b a b) (dualData N d r s r s)) := by
  ipra_name_ring with [factors N d a b r s hN hd,
    factor_name N d a b hN hd,inverse_name N d a b hN hd,inverse_pair N d a b hN hd,
    factor_name N d r s hN hd,inverse_name N d r s hN hd,inverse_pair N d r s hN hd,
    factor_name N d (a+r) (b+s) hN hd,inverse_name N d (a+r) (b+s) hN hd,inverse_pair N d (a+r) (b+s) hN hd,
    factor_name N d (a-r) (b-s) hN hd,inverse_name N d (a-r) (b-s) hN hd,inverse_pair N d (a-r) (b-s) hN hd]
    using [dualData,dualF,pairData,pairF]

theorem translated (N d : PTm n) (a b r s u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let x := displace N a u
    let y := displace N b v
    Γ ⊢[PRAAx] crossEquivalent dualF (multiplyF dualF dualF)
      (dualData N d (displace N (a+r) u) (displace N (b+s) v) (displace N (a-r) u) (displace N (b-s) v))
      (multiplyData dualF dualF (dualData N d x y x y) (dualData N d r s r s)) := by
  intro x y
  refine cross_trans _ _ _ _ _ _ ?_ (inverses N d x y r s hN hd)
  exact NameTactics.multiply_cross
    (inverse_equiv N N d _ _ _ _ hN hN hd (by ipra_lc [x,displace]) (by ipra_lc [y,displace]))
    (inverse_equiv N N d _ _ _ _ hN hN hd (by ipra_lc [x,displace]) (by ipra_lc [y,displace]))

#print axioms inverses
#print axioms translated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPolarInverse
