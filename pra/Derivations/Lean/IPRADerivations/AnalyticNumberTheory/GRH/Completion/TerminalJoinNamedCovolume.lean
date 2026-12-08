import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinNearBound

/-!
# The cofinal near bound from a two-sided bound on one named covolume

`TerminalNamedCovolumeComparison.terminal_volumes_of_named_covolume` derives the two volume rows from
a lower and an upper exponential bound on the same named real `vol(point)` (the squared covolume) at
a common denominator `Dc`,

    exp(longExponent / Dc) ≤ vol(point) ≤ exp(shortExponent / Dc),

and returns them at the volume halves of the short exponent. These are the halves `shortPosHalf`,
`shortNegHalf` at which `TerminalJoinNearBound.near_bound_at_short_halves` takes the arithmetic height
budget. This module brings the named-covolume route to the same literal formula and the same consumer:

* `covolumeFloor` (package C2, with C3): the lower bound, with the long exponent
  `dim·height + 2r·gp − (9·dim·U + 2r·gm + el)`;
* `covolumeCap` (packages A1, A2, with C3): the upper bound, with the short exponent
  `r·height + r·W + r·U + 2r·gp + eu − (r·T + 2r·gm)`;
* `near_terminal_of_named_covolume`: the terminal comparison at the consumer's arguments from the rank
  fraction, the reserve, the floor and the cap;
* `near_bound_of_named_covolume`: the cofinal near bound from the public guards and these four
  formulas.

So the two routes are alternatives for one row. Both give the lower volume row at the halves of the
short exponent: the arithmetic route from `longHeightBudget`, the level allowance and the translate
count; the named route from `covolumeFloor` and `covolumeCap`. The cap is produced, for the staged
Hadamard bound of the stacked short rows, by
`TerminalStagedShortCovolumeComparison.short_volume_order_of_class_caps`. No theorem in the tree
concludes the floor (`longExponent` occurs only in hypotheses): the arithmetic height route ends at
`heightBudget` and is not converted to a bound on a named real.

Nothing here proves the rank fraction, the reserve, the floor or the cap.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinNamedCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianSignedRealExponentialOrder (expF)
open RationalIntegerNormalization (normalize)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces near_bound_with_computed_places totalPlaceCount)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalNamedCovolumeComparison (longExponent shortExponent terminal_volumes_of_named_covolume)
open TerminalJoinComparison (terminal_comparisons_rows)
open TerminalJoinNearBound

variable {Γ : List (Fm PTm 1)}
local notation "expData" => GaussianRealExponentialPositiveRepresentative.originalData

/-- **Covolume floor** (package C2, with C3 for the name). The named real `vol(point)` is at least the
exponential of the long exponent `(dim·height + 2r·gp − 9·dim·U − 2r·gm − el)/Dc`: the lower bound on
the squared covolume of the selected family from the height of its integral completion, with all
allowances already paid. -/
def covolumeFloor (s : Inputs) (vol : PR 2) (n t M r dim height gp gm el point Dc : PTm 1) :
    Fm PTm 1 :=
  realOrder expF vol (expData (normalize (longExponent r dim height (loss s n t M) gp gm el) Dc)) point

/-- **Covolume cap** (packages A1 and A2, with C3 for the name). The same named real `vol(point)` is at
most the exponential of the short exponent
`(r·height + r·W + r·U + 2r·gp + eu − r·T − 2r·gm)/Dc`: the Hadamard bound for the `r` short projected
columns, with the local colengths summed to the amounts `T`, `W`. -/
def covolumeCap (s : Inputs) (vol : PR 2) (n t M r height gp gm eu point Dc : PTm 1) : Fm PTm 1 :=
  realOrder vol expF point (expData (normalize
    (shortExponent r height (loss s n t M) (left s n t M) (right s n t M) gp gm eu) Dc))

/-- The terminal comparison at the arguments of `near_bound_with_computed_places`, at the halves of the
short exponent, from a two-sided bound on one named covolume. -/
theorem near_terminal_of_named_covolume (s : Inputs) (vol : PR 2)
    (n t M r dim height gp gm eu el point Dc : PTm 1)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (floor : Γ ⊢[PRAAx] covolumeFloor s vol n t M r dim height gp gm el point Dc)
    (cap : Γ ⊢[PRAAx] covolumeCap s vol n t M r height gp gm eu point Dc) :
    Γ ⊢[PRAAx] terminalComparisons (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n)
      (baseLogNum s n t M) (baseLogDen s n t M) r dim (base s n t) height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm eu el := by
  have volumes := terminal_volumes_of_named_covolume vol point Dc r dim height (loss s n t M)
    (left s n t M) (right s n t M) gp gm eu el hDc floor cap
  rw [terminal_comparisons_rows]
  unfold TerminalJoinRows.rows
  exact .andI rank (.andI reserve volumes)

/-- **The cofinal near bound from one named covolume.** Beyond the cutoff floor,
`n^t · E^(2t) ≤ D^(2t) · n`, given a selected family of size `1 ≤ r ≤ dim` with its rank fraction,
the rounding reserve, and a lower and an upper exponential bound on the same named covolume. -/
theorem near_bound_of_named_covolume (s : Inputs) (vol : PR 2)
    (n t M r dim height gp gm eu el point Dc : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (floor : Γ ⊢[PRAAx] covolumeFloor s vol n t M r dim height gp gm el point Dc)
    (cap : Γ ⊢[PRAAx] covolumeCap s vol n t M r height gp gm eu point Dc) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  exact near_bound_with_computed_places s n t M r dim height _ _ gp gm eu el srcF srcG large hM hr hrv
    (near_terminal_of_named_covolume s vol n t M r dim height gp gm eu el point Dc hDc rank reserve
      floor cap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinNamedCovolume
