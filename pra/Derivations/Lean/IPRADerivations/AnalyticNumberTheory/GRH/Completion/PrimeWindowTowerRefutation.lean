import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyTower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyDecision

/-!
# The tower statement from a refutation of an empty window

`towerContext T` is the list of hypotheses under which the fixed-base tower statement
`PrimeWindowSupplyTower.towerSupply T` has to produce a prime: the five guards on the base `M`,
the exponent `A`, the level `e` and the width `W`, then, for a start `L`, the two range conditions
and the hypothesis that the dyadic window `[L, 2^W·L]` contains no prime `p ≡ 1 (mod M^e)`.

`tower_supply_of_refutation`: a derivation of falsity from `towerContext T` is a derivation of
`towerSupply T` in the empty context. This is the form in which a contour argument by
contradiction concludes. The module does not derive falsity from `towerContext T` for any `T`.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerRefutation

open_ipra
open PrimeWindowSupplyDecision (intervalEmpty start_supply_of_refutation)
open PrimeWindowSupplyTower (towerSupply)

/-- The guards of the tower statement. Free variables: `M = var 0`, `A = var 1`, `e = var 2`,
`W = var 3`. The list is in the order in which five implication introductions produce it. -/
def towerGuards (T : PTm 2) : List (Fm PTm 4) :=
  [le (inst2 T (var 0) (var 1)) (var 3), le (pw (var 0) (var 2)) (pw (var 3) (var 1)),
    le two (var 2), dvd (two*two) (var 0), le one (var 0)]

/-- The hypotheses of the refutation. The new variable `var 0` is the start `L`; the variables of
the guards are shifted: `M = var 1`, `A = var 2`, `e = var 3`, `W = var 4`. The first hypothesis
says that no prime `p ≡ 1 (mod M^e)` lies in `[L, 2^W·L]`, the next two that
`2^W ≤ L ≤ 2^(W^A)`. -/
def towerContext (T : PTm 2) : List (Fm PTm 5) :=
  intervalEmpty (Syn.shift (pw (var 0) (var 2) : PTm 4)) (var 0)
      (pw two (Syn.shift (var 3 : PTm 4))*var 0) ::
    le (var 0) (pw two (pw (Syn.shift (var 3 : PTm 4)) (Syn.shift (var 1 : PTm 4)))) ::
    le (pw two (Syn.shift (var 3 : PTm 4))) (var 0) :: (towerGuards T).map Fm.shift

/-- **The tower statement from a refutation.** If the hypotheses `towerContext T` are
contradictory, the fixed-base tower statement with threshold `T` is derivable. -/
theorem tower_supply_of_refutation (T : PTm 2)
    (refute : towerContext T ⊢[PRAAx] Fm.bot) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T :=
  .impI (.impI (.impI (.impI (.impI (start_supply_of_refutation _ _ _ refute)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerRefutation
