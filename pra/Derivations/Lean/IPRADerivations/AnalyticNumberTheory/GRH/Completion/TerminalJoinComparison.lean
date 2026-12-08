import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarReduction

/-!
# The literal terminal comparison from the arithmetic height budget

`PrimeRemainderPairedNearBound.terminalComparisons s u c n m logB logDen r dim level height vp vm gp gm
eu el` is the four rows of `TerminalJoinRows.rows` at the selected far cutoff `N`, the left and right
amounts `T`, `W` and the loss unit `U` of `TerminalScalarReduction`
(`terminal_comparisons_rows`, by `rfl`).

The loss unit is `U = (φ(q)·c·logB⁴)·(D·u·F·G)`, with `q` the near modulus, `c` the total place count,
`u` the number of fixed places, and `D`, `F`, `G` the denominators of the near remainder and of the
two far remainders. The lower volume row of `EffectiveIndexPayment.lower_volume_of_index_charge` is
stated at a loss `(A·logB⁴)·Z`. The two shapes agree syntactically at

    A = φ(q)·c   (`lossWeight`),      Z = D·u·F·G   (`lossScale`),

(`loss_unit_shape`, by `rfl`): no rearrangement is needed. The index charge of `τ` translates of
ramified source dimension `dimR` at this loss is therefore
`τ·dimR·(φ(q)·c·logB³·logDen)·(D·u·F·G)` (`terminalIndexCharge`).

For arbitrary terms in an arbitrary context of one free variable this module derives:

* `terminal_of_height_budget`: the literal formula at arbitrary volume halves `vp`, `vm` from
  `r ≤ dim`, the rank fraction, the reserve, the upper volume row at these halves, the level
  allowance, the translate count and the height budget at the same halves and the terminal index
  charge;
* `terminal_at_short_halves`: the same at the halves `shortPosAt`, `shortNegAt` of the short exponent,
  where the upper row is an identity and no short-side hypothesis remains;
* `terminal_of_retained_budget`: the same from the retained inequality in place of the height budget;
* `scalar_of_height_budget`, `scalar_at_short_halves`: the main inequality `T ≤ W + 11·U`.

Nothing here proves the rank fraction, the reserve, the upper row at general halves, the level
allowance, the translate count or the height budget. They are the hypotheses `rank`, `reserve`,
`upper`, `levelPay`, `count`, `budget` of `terminal_of_height_budget`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinComparison

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderHarmonicBound (remainderDen)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalSignedComparison (upperVolume)
open TerminalLongFormBudget (rankFactor heightBudget)
open EffectiveIndexPayment (indexCharge)
open TerminalScalarReduction (leftAmount rightAmount lossUnit)
open TerminalJoinRows (rows shortPos shortNeg retainedBudget rows_of_height_budget rows_at_short_halves
  height_of_retained main_of_rows)

variable {Γ : List (Fm PTm 1)}

/-- The weight `A = φ(q)·c` of the loss unit: the totient of the near modulus times the total place
count. -/
def lossWeight (s : Inputs) (c n : PTm 1) : PTm 1 :=
  phi (scalarAt (nearSource s n).modulus (var 0))*c

/-- The scale `Z = D·u·F·G` of the loss unit: the denominator of the near remainder, the number of
fixed places and the denominators of the two far remainders at the selected cutoff. -/
def lossScale (s : Inputs) (u c n : PTm 1) : PTm 1 :=
  let x : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  let near := nearSource s n
  let y := pairT N x
  let F := remainderDen (atCutoff f.arithmetic) y
  let G := remainderDen (atCutoff g.arithmetic) y
  let D := remainderDen near x
  D*u*F*G

/-- The loss unit has literally the shape `(A·logB⁴)·Z` of the index payment. -/
theorem loss_unit_shape (s : Inputs) (u c n logB : PTm 1) :
    lossUnit s u c n logB = (lossWeight s c n*pw logB (num 4))*lossScale s u c n := rfl

/-- The terminal comparison is the four rows at the selected cutoff, the two amounts and the loss
unit. -/
theorem terminal_comparisons_rows (s : Inputs)
    (u c n m logB logDen r dim level height vp vm gp gm eu el : PTm 1) :
    terminalComparisons s u c n m logB logDen r dim level height vp vm gp gm eu el =
      rows (selectedCutoff s u c) level r dim height (lossUnit s u c n logB)
        (leftAmount s u c n m logDen) (rightAmount s u c n m logDen) vp vm gp gm eu el := rfl

/-- The index charge of `translates` translates of ramified source dimension `dimR` at the terminal
loss: `translates·dimR·(φ(q)·c·logB³·logDen)·(D·u·F·G)`. -/
def terminalIndexCharge (s : Inputs) (u c n logB logDen translates dimR : PTm 1) : PTm 1 :=
  indexCharge translates dimR (lossWeight s c n) logB logDen (lossScale s u c n)

/-- The positive volume half of the short exponent at the terminal amounts:
`r·height + r·W + r·U + 2r·gp + eu`. -/
def shortPosAt (s : Inputs) (u c n m logB logDen r height gp eu : PTm 1) : PTm 1 :=
  shortPos r height (lossUnit s u c n logB) (rightAmount s u c n m logDen) gp eu

/-- The negative volume half of the short exponent at the terminal amounts: `r·T + 2r·gm`. -/
def shortNegAt (s : Inputs) (u c n m logDen r gm : PTm 1) : PTm 1 :=
  shortNeg r (leftAmount s u c n m logDen) gm

/-- **The join at the terminal terms.** The literal terminal comparison, at arbitrary volume halves,
from the selected-family inequalities, the upper volume row and the arithmetic height budget. -/
theorem terminal_of_height_budget (s : Inputs)
    (u c n m logB logDen r dim level height vp vm gp gm eu el levelNumerator translates dimR : PTm 1)
    (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] le (rankFactor (selectedCutoff s u c) level*dim)
      ((rankFactor (selectedCutoff s u c) level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*lossUnit s u c n logB))
    (upper : Γ ⊢[PRAAx] upperVolume r height (lossUnit s u c n logB) (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen) vp vm gp gm eu)
    (levelPay : Γ ⊢[PRAAx] le levelNumerator (lossUnit s u c n logB))
    (count : Γ ⊢[PRAAx] le (translates*dimR*logDen) (num 3*dim*logB))
    (budget : Γ ⊢[PRAAx] heightBudget (selectedCutoff s u c) level levelNumerator r dim height
      (lossUnit s u c n logB) vp vm gp gm (terminalIndexCharge s u c n logB logDen translates dimR) el) :
    Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen r dim level height vp vm gp gm eu el :=
  rows_of_height_budget (selectedCutoff s u c) level levelNumerator r dim height
    (leftAmount s u c n m logDen) (rightAmount s u c n m logDen) vp vm gp gm eu el translates dimR
    (lossWeight s c n) logB logDen (lossScale s u c n) hrv rank reserve upper levelPay count budget

/-- **The join at the halves of the short exponent.** The literal terminal comparison with no
short-side hypothesis: the upper row is an identity, and the height budget is taken at these halves. -/
theorem terminal_at_short_halves (s : Inputs)
    (u c n m logB logDen r dim level height gp gm eu el levelNumerator translates dimR : PTm 1)
    (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] le (rankFactor (selectedCutoff s u c) level*dim)
      ((rankFactor (selectedCutoff s u c) level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*lossUnit s u c n logB))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator (lossUnit s u c n logB))
    (count : Γ ⊢[PRAAx] le (translates*dimR*logDen) (num 3*dim*logB))
    (budget : Γ ⊢[PRAAx] heightBudget (selectedCutoff s u c) level levelNumerator r dim height
      (lossUnit s u c n logB) (shortPosAt s u c n m logB logDen r height gp eu)
      (shortNegAt s u c n m logDen r gm) gp gm
      (terminalIndexCharge s u c n logB logDen translates dimR) el) :
    Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen r dim level height
      (shortPosAt s u c n m logB logDen r height gp eu) (shortNegAt s u c n m logDen r gm)
      gp gm eu el :=
  rows_at_short_halves (selectedCutoff s u c) level levelNumerator r dim height
    (leftAmount s u c n m logDen) (rightAmount s u c n m logDen) gp gm eu el translates dimR
    (lossWeight s c n) logB logDen (lossScale s u c n) hrv rank reserve levelPay count budget

/-- The same from the retained inequality
`dim·height + r·T ≤ r·height + r·W + r·U + 2·idx + completionCost + dim·(ℓ+U) + eu + el`,
in which neither the volume nor the gain occurs. -/
theorem terminal_of_retained_budget (s : Inputs)
    (u c n m logB logDen r dim level height gp gm eu el levelNumerator translates dimR : PTm 1)
    (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] le (rankFactor (selectedCutoff s u c) level*dim)
      ((rankFactor (selectedCutoff s u c) level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*lossUnit s u c n logB))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator (lossUnit s u c n logB))
    (count : Γ ⊢[PRAAx] le (translates*dimR*logDen) (num 3*dim*logB))
    (retained : Γ ⊢[PRAAx] retainedBudget (selectedCutoff s u c) level levelNumerator r dim height
      (lossUnit s u c n logB) (leftAmount s u c n m logDen) (rightAmount s u c n m logDen)
      (terminalIndexCharge s u c n logB logDen translates dimR) eu el) :
    Γ ⊢[PRAAx] terminalComparisons s u c n m logB logDen r dim level height
      (shortPosAt s u c n m logB logDen r height gp eu) (shortNegAt s u c n m logDen r gm)
      gp gm eu el :=
  terminal_at_short_halves s u c n m logB logDen r dim level height gp gm eu el levelNumerator
    translates dimR hrv rank reserve levelPay count
    (height_of_retained (selectedCutoff s u c) level levelNumerator r dim height
      (lossUnit s u c n logB) (leftAmount s u c n m logDen) (rightAmount s u c n m logDen) gp gm
      (terminalIndexCharge s u c n logB logDen translates dimR) eu el retained)

/-- **The main inequality from the join.** `T ≤ W + 11·U` for a positive selected rank, a positive
selected cutoff and a level at least five. -/
theorem scalar_of_height_budget (s : Inputs)
    (u c n m logB logDen r dim level height vp vm gp gm eu el levelNumerator translates dimR : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hN : Γ ⊢[PRAAx] le one (selectedCutoff s u c))
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (rank : Γ ⊢[PRAAx] le (rankFactor (selectedCutoff s u c) level*dim)
      ((rankFactor (selectedCutoff s u c) level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*lossUnit s u c n logB))
    (upper : Γ ⊢[PRAAx] upperVolume r height (lossUnit s u c n logB) (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen) vp vm gp gm eu)
    (levelPay : Γ ⊢[PRAAx] le levelNumerator (lossUnit s u c n logB))
    (count : Γ ⊢[PRAAx] le (translates*dimR*logDen) (num 3*dim*logB))
    (budget : Γ ⊢[PRAAx] heightBudget (selectedCutoff s u c) level levelNumerator r dim height
      (lossUnit s u c n logB) vp vm gp gm (terminalIndexCharge s u c n logB logDen translates dimR) el) :
    Γ ⊢[PRAAx] le (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen+num 11*lossUnit s u c n logB) :=
  TerminalScalarReduction.scalar_of_terminal s u c n m logB logDen r dim level height vp vm gp gm
    eu el hr hrv hN hLevel
    (terminal_of_height_budget s u c n m logB logDen r dim level height vp vm gp gm eu el
      levelNumerator translates dimR hrv rank reserve upper levelPay count budget)

/-- The main inequality `T ≤ W + 11·U` from the join at the halves of the short exponent. -/
theorem scalar_at_short_halves (s : Inputs)
    (u c n m logB logDen r dim level height gp gm eu el levelNumerator translates dimR : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hN : Γ ⊢[PRAAx] le one (selectedCutoff s u c))
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (rank : Γ ⊢[PRAAx] le (rankFactor (selectedCutoff s u c) level*dim)
      ((rankFactor (selectedCutoff s u c) level+one)*r))
    (reserve : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*lossUnit s u c n logB))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator (lossUnit s u c n logB))
    (count : Γ ⊢[PRAAx] le (translates*dimR*logDen) (num 3*dim*logB))
    (budget : Γ ⊢[PRAAx] heightBudget (selectedCutoff s u c) level levelNumerator r dim height
      (lossUnit s u c n logB) (shortPosAt s u c n m logB logDen r height gp eu)
      (shortNegAt s u c n m logDen r gm) gp gm
      (terminalIndexCharge s u c n logB logDen translates dimR) el) :
    Γ ⊢[PRAAx] le (leftAmount s u c n m logDen)
      (rightAmount s u c n m logDen+num 11*lossUnit s u c n logB) :=
  TerminalScalarReduction.scalar_of_terminal s u c n m logB logDen r dim level height _ _ gp gm
    eu el hr hrv hN hLevel
    (terminal_at_short_halves s u c n m logB logDen r dim level height gp gm eu el
      levelNumerator translates dimR hrv rank reserve levelPay count budget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinComparison
