import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinCeiling

/-!
# The producers of the determinant branch deliver the scalar inequality with eleven

`TerminalJoinNearBound.near_scalar_at_short_halves` and
`TerminalJoinCeiling.near_scalar_of_completion_ceiling_at_short_halves` conclude
`left s n t M ≤ right s n t M + 11 · loss s n t M`. The three terms are `leftAmount`, `rightAmount`,
`lossUnit` of `TerminalScalarReduction` at the near configuration `atNear s n t`, the computed places,
the selected far cutoff, the conductor and the weight base, i.e. literally the hypothesis `scalar` of
`ScalarElevenCofinal.near_bound_of_scalar11` (and, at `n = cutoffCoordinate`,
`ScalarElevenCofinal.scalarAtCutoff11`). This module records the connection, for arbitrary terms in an
arbitrary context of one free variable:

* `near_bound_of_main11`: the cofinal near bound at order `t` from the producers' main inequality;
* `scalar11_of_main`: `scalarAtCutoff11 s t M` from the main inequality at `n = cutoffCoordinate`;
* `scalar11_of_completion_ceiling`: `scalarAtCutoff11 s t M` from the hypotheses of
  `near_scalar_of_completion_ceiling_at_short_halves` at `n = cutoffCoordinate`.

Not proved here: every hypothesis of `near_scalar_of_completion_ceiling_at_short_halves` (the guards,
`1 ≤ r ≤ dim`, `rank`, `count`, `reserve`, `levelPay`, and the packages C0 to C4: `fullRank`, `coverage`,
`places`, `finite`, `roots`, `finitePaid`, `paid`, `payRead`, `pay`) remains an explicit hypothesis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenProducer

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicFiniteHeight (primeCertificates)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (cutoffCoordinate)
open TerminalJoinNearBound (left right loss rankFraction translateCount roundingReserve levelAllowance
  shortPosHalf shortNegHalf)
open TerminalJoinCeiling (scalarFullRank denominatorCoverage finiteCapsPositive archimedeanRootCap
  finitePlaceBudget ceilingPrecision readingPrecision errorPrecision
  near_scalar_of_completion_ceiling_at_short_halves)
open ScalarElevenCofinal (near_bound_of_scalar11 scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)}

/-- **The cofinal near bound from the producers' main inequality** `T ≤ W + 11·U`. -/
theorem near_bound_of_main11 (s : Inputs) (n t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (main : Γ ⊢[PRAAx] le (left s n t M) (right s n t M+num 11*loss s n t M)) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) :=
  near_bound_of_scalar11 s n t M srcF srcG large hM main

/-- The producers' main inequality at the cutoff coordinate is `scalarAtCutoff11`. -/
theorem scalar11_of_main (s : Inputs) (t M : PTm 1)
    (main : Γ ⊢[PRAAx] le (left s cutoffCoordinate t M)
      (right s cutoffCoordinate t M+num 11*loss s cutoffCoordinate t M)) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  main

/-- **`scalarAtCutoff11` from the long-completion ceiling hypotheses** at the cutoff coordinate. -/
theorem scalar11_of_completion_ceiling (s : Inputs)
    (t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W C S deg K p Dc readError k pCap capError : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r dim)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s cutoffCoordinate t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s cutoffCoordinate t M levelNumerator)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Γ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (finite : Γ ⊢[PRAAx] finiteCapsPositive T C deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s cutoffCoordinate t M levelNumerator r dim height
      (shortPosHalf s cutoffCoordinate t M r height gp eu) (shortNegHalf s cutoffCoordinate t M r gm)
      gp gm translates dimR T C S deg Dc capError k a e)
    (paid : Γ ⊢[PRAAx] ceilingPrecision Dc k r capError pCap a e)
    (payRead : Γ ⊢[PRAAx] readingPrecision Dc readError p)
    (pay : Γ ⊢[PRAAx] errorPrecision Dc readError p deg S el) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  scalar11_of_main s t M
    (near_scalar_of_completion_ceiling_at_short_halves s cutoffCoordinate t M r dim height gp gm eu el
      levelNumerator translates dimR F G T W C S deg K p Dc readError k pCap capError a e
      srcF srcG large hM hr hrv rank count reserve levelPay hdeg hS hDc fullRank coverage places finite
      roots finitePaid paid payRead pay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenProducer
