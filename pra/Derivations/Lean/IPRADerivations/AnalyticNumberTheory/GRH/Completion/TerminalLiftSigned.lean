import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPriceBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossProduct

/-! A separate signed logarithmic allowance for each step of the jet
program. A prefix consumes one numerator unit per ceiling and two
whole units per residual. Its value is a pair of natural sums. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSigned

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalCompletionCeilingHeight (ceilingClock)
open TerminalCompletionCeilingLogarithm (subst_ceilingLogCost)
open TerminalCrossProduct (subst_numerator subst_denominator)
open TerminalLiftKernel.Program (charge)
open TerminalRateCeiling (under top bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst ceilingClock [subst_ceilingLogCost]
ipra_subst top [subst_ceilingClock,subst_numerator]
ipra_subst bottom [subst_ceilingClock,subst_denominator]
ipra_subst under

def partialCost (r : ZB) (J k y : PTm n) (i : ZT n) :=
  i+r.sum k y+ZT.ofNat (k*(two*J+one))

ipra_subst partialCost

theorem start (r : ZB) (J y : PTm n) (i : ZT n) :
    Γ ⊢[PRAAx] ZT.eq i (partialCost r J zero y i) := by
  apply ZT.derive
  simp only [partialCost,ZT.toZ_add,ZB.toZ_sum_zero,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem step (r : ZB) (J k y : PTm n) (i : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (partialCost r J k y i+ZT.ofNat one+charge J (r.val k y))
      (partialCost r J (succ k) y i) := by
  apply ZT.derive
  simp only [partialCost,charge,ZT.toZ_add,ZB.toZ_sum_succ,ZT.toZ_ofNat]
  ipra_simps
  ring

#print axioms start
#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftSigned
