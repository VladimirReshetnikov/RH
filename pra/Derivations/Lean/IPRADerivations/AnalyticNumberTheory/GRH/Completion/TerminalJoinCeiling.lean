import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinNearBound
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingHeight

/-!
# The cofinal near bound from the product formula of the long completion

`TerminalJoinNearBound.near_bound_of_height_budget` leaves the arithmetic height budget
`longHeightBudget` as a hypothesis. `TerminalCompletionCeilingHeight.height_budget_of_paid_completion_ceiling`
derives a height budget from the product formula for a nonzero rational norm: the norm of the scalar
`G` in the monic algebra `ℚ[x]/(F)` of degree `deg`, with certified local bounds at the primes below a
cutoff `C` and an archimedean cap that is the ceiling of the exponential of the completion exponent
`r·a + (k−r)·e` at a common denominator `Dc`. This module substitutes that theorem at the arguments of
the cofinal consumer and names its hypotheses (work packages of
`grh_ipra_proof_plan/generated/work_packages.tex`):

* `scalarFullRank` (C0): the multiplication matrix of `G` has full rank `deg`, so its norm is nonzero;
* `denominatorCoverage` (C1): the cutoff `C` exceeds the denominator of the `S`-th power of the norm;
* `RationalMonicFiniteHeight.primeCertificates F G T W C S deg` (C1, C2): for every prime `p < C`, a
  place table and two integral inverse certificates with the signed local cap of the table `T`;
* `finiteCapsPositive` (C1): the numerator and denominator products of the local caps are positive;
* `archimedeanRootCap` (C2, from A1 and the auxiliary completion): every root product of the
  characteristic polynomial is at most the `deg`-th power of the ceiling of
  `exp((r·a + (k−r)·e)/Dc)`;
* `finitePlaceBudget` (C2 with A2; C3 because it contains the volume halves): the logarithm of the
  finite-place cap product is at most `deg·S` times the signed height difference, less the
  archimedean charge `S·deg·(r·a + (k−r)·e + capError)`, at the denominator `Dc`;
* `ceilingPrecision`, `readingPrecision`, `errorPrecision` (C4): three numerical payments for the
  ceiling, the logarithm reading and the rounding error `el`.

Theorems, for arbitrary terms in an arbitrary context of one free variable:

* `long_height_budget_of_ceiling`: `longHeightBudget` from these hypotheses;
* `near_bound_of_completion_ceiling`: the cofinal near bound from the public guards, `1 ≤ r ≤ dim`,
  the rank fraction, the translate count, the reserve, the level allowance, the short-side volume row
  and the hypotheses above;
* `near_bound_of_completion_ceiling_at_short_halves`: the same at the halves of the short exponent,
  with no short-side volume row;
* `near_scalar_of_completion_ceiling_at_short_halves`: the main inequality `T ≤ W + 11·U` from the
  same hypotheses.

None of the named hypotheses is proved here. In the GRH tree they occur only as hypotheses:
`height_budget_of_paid_completion_ceiling` has no caller, and no theorem concludes any of them at
terminal data. The terms `F G T W C S deg K p Dc readError k pCap capError a e` are arbitrary: nothing
identifies them with a lattice, a completion or a global scalar. That identification is the content of
packages C0 to C3.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (powerCaps numeratorProduct denominatorProduct)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianPositiveRationalLogarithm (logF)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalMonicFiniteHeight (primeCertificates)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCompletionCeilingHeight (archimedeanCharge height_budget_of_paid_completion_ceiling)
open TerminalCompletionCeilingLogarithm (capRadius ceilingLogCost)
open TerminalCompletionExponential (completionExponent)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalJoinNearBound

variable {Γ : List (Fm PTm 1)}
local notation "logData" => GaussianPositiveRationalLogarithm.data

/-! ## What the long completion owes -/

/-- **Nonzero norm** (package C0). The multiplication matrix of the scalar `G` in the monic algebra
defined by `F`, of degree `deg`, has rank `deg`. Hence `RationalMonicScalarNorm.norm F G deg` is a
nonzero rational and the product formula applies to it. -/
def scalarFullRank (F G deg : PTm 1) : Fm PTm 1 :=
  GaussianRationalRankNullityCriterion.rank (RationalMonicScalarNorm.embeddedMatrix F G deg) deg deg ≐ deg

/-- **Finite support** (package C1). The prime cutoff `C` exceeds the denominator of the `S`-th power
of the norm, so no prime at or above `C` contributes a negative valuation. -/
def denominatorCoverage (F G C S deg : PTm 1) : Fm PTm 1 :=
  lt (RationalSupMetric.denominatorOf
    (RationalScalarPowerGaussianEmbedding.power (RationalMonicScalarNorm.norm F G deg) S)) C

/-- **Positive local caps** (package C1). The product over the primes below `C` of the numerators of
the local caps of the table `T`, raised to `deg`, and the product of their denominators, are positive.
Their quotient is the finite-place factor of the product formula. -/
def finiteCapsPositive (T C deg : PTm 1) : Fm PTm 1 :=
  GaussianPositiveRationalLogarithm.source (numeratorProduct (powerCaps T C deg) C)
    (denominatorProduct (powerCaps T C deg) C)

/-- **Archimedean cap** (package C2; the exponents come from A1 and the auxiliary completion). Every
computed root product of the characteristic polynomial of the multiplication matrix is, up to the
slack `K`, at most `(Uc/Vc)^deg`, where `Uc/Vc` is the rational ceiling at precision `pCap` of
`exp((r·a + (k−r)·e)/Dc)`: `r` short columns of exponent `a` and `k − r` auxiliary columns of
exponent `e`. -/
def archimedeanRootCap (F G deg K Dc k r pCap : PTm 1) (a e : ZT 1) : Fm PTm 1 :=
  let x := embed (normalize (completionExponent k r a e) Dc)
  let R := capRadius Dc (completionExponent k r a e)
  let Uc := ceilingNumerator constantF R x pCap
  let Vc := ceilingDenominator constantF R x pCap
  GaussianCharacteristicDeterminantProduct.rootProductBounds
    (RationalMonicScalarNorm.embeddedMatrix F G deg) deg (pw Uc deg) (pw Vc deg) K

/-- **Finite-place budget** (package C2 with the local colengths of A2; C3 because the volume halves
`vp`, `vm` occur). The logarithm of the finite-place cap product is at most

    (deg·S·Δ − S·deg·(r·a + (k−r)·e + capError)) / Dc,

where `Δ` is the signed difference of the two sides of the height budget
(`TerminalCompletionNormHeight.completionHeightDifference`):
`vp + 2·charge + completionCost + dim·(ℓ + U) + 2r·gm − (dim·height + 2r·gp + vm)`. -/
def finitePlaceBudget (s : Inputs)
    (n t M levelNumerator r dim height vp vm gp gm translates dimR T C S deg Dc capError k : PTm 1)
    (a e : ZT 1) : Fm PTm 1 :=
  let cap := archimedeanCharge deg S capError (completionExponent k r a e)
  let total := ZT.ofNat (deg*S)*completionHeightDifference (farCutoff s n t) (base s n t) levelNumerator
    r dim height (loss s n t M) vp vm gp gm (charge s n t M translates dimR)
  realOrder logF constantF
    (logData (numeratorProduct (powerCaps T C deg) C) (denominatorProduct (powerCaps T C deg) C))
    (embed (normalize (total-cap) Dc))

/-- **Ceiling precision** (package C4). The cost of the logarithm of the exponential ceiling at the
denominator `Dc` is paid by `capError` units at precision `pCap`. -/
def ceilingPrecision (Dc k r capError pCap : PTm 1) (a e : ZT 1) : Fm PTm 1 :=
  le (ceilingLogCost Dc (completionExponent k r a e)*Dc) (capError*unit pCap)

/-- **Reading precision** (package C4). `2·Dc ≤ readError·unit p`: the two sampling errors of the
logarithm at precision `p` fit in `readError`. -/
def readingPrecision (Dc readError p : PTm 1) : Fm PTm 1 := le (two*Dc) (readError*unit p)

/-- **Error payment** (package C4). `Dc + readError·unit p ≤ deg·S·el·unit p`: the rounding error `el`
of the lower volume row pays the reading of the logarithm. -/
def errorPrecision (Dc readError p deg S el : PTm 1) : Fm PTm 1 :=
  le (Dc+readError*unit p) (((deg*S)*el)*unit p)

/-! ## The height budget and the near bound -/

/-- The long-side height budget at the consumer's arguments from the product formula of the long
completion. -/
theorem long_height_budget_of_ceiling (s : Inputs)
    (n t M levelNumerator r dim height vp vm gp gm translates dimR el : PTm 1)
    (F G T W C S deg K p Dc readError k pCap capError : PTm 1) (a e : ZT 1)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Γ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (finite : Γ ⊢[PRAAx] finiteCapsPositive T C deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s n t M levelNumerator r dim height vp vm gp gm
      translates dimR T C S deg Dc capError k a e)
    (paid : Γ ⊢[PRAAx] ceilingPrecision Dc k r capError pCap a e)
    (payRead : Γ ⊢[PRAAx] readingPrecision Dc readError p)
    (pay : Γ ⊢[PRAAx] errorPrecision Dc readError p deg S el) :
    Γ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height vp vm gp gm translates dimR el :=
  height_budget_of_paid_completion_ceiling F G T W C S deg K p Dc (farCutoff s n t) (base s n t)
    levelNumerator r dim height (loss s n t M) vp vm gp gm (charge s n t M translates dimR) readError
    el k pCap capError a e hdeg hS hDc fullRank coverage places paid roots finite finitePaid payRead pay

/-- **The cofinal near bound from the product formula of the long completion.** Beyond the cutoff
floor, `n^t · E^(2t) ≤ D^(2t) · n`, from the public guards and: the selected family (`hr`, `hrv`,
`rank`, `count`), the bookkeeping (`reserve`, `levelPay`), the short-side volume row (`upper`) and the
long completion (`hdeg` to `pay`). -/
theorem near_bound_of_completion_ceiling (s : Inputs)
    (n t M r dim height vp vm gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W C S deg K p Dc readError k pCap capError : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (upper : Γ ⊢[PRAAx] shortVolumeRow s n t M r height vp vm gp gm eu)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Γ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (finite : Γ ⊢[PRAAx] finiteCapsPositive T C deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s n t M levelNumerator r dim height vp vm gp gm
      translates dimR T C S deg Dc capError k a e)
    (paid : Γ ⊢[PRAAx] ceilingPrecision Dc k r capError pCap a e)
    (payRead : Γ ⊢[PRAAx] readingPrecision Dc readError p)
    (pay : Γ ⊢[PRAAx] errorPrecision Dc readError p deg S el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) :=
  near_bound_of_height_budget s n t M r dim height vp vm gp gm eu el levelNumerator translates dimR
    srcF srcG large hM hr hrv rank count reserve levelPay upper
    (long_height_budget_of_ceiling s n t M levelNumerator r dim height vp vm gp gm translates dimR el
      F G T W C S deg K p Dc readError k pCap capError a e hdeg hS hDc fullRank coverage places finite
      roots finitePaid paid payRead pay)

/-- **The same with no short-side volume row.** At the volume halves of the short exponent the upper
row is an identity. The short-side estimate then enters only through `finitePaid`, where these halves
occur in the height difference. -/
theorem near_bound_of_completion_ceiling_at_short_halves (s : Inputs)
    (n t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W C S deg K p Dc readError k pCap capError : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Γ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (finite : Γ ⊢[PRAAx] finiteCapsPositive T C deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s n t M levelNumerator r dim height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm translates dimR T C S
      deg Dc capError k a e)
    (paid : Γ ⊢[PRAAx] ceilingPrecision Dc k r capError pCap a e)
    (payRead : Γ ⊢[PRAAx] readingPrecision Dc readError p)
    (pay : Γ ⊢[PRAAx] errorPrecision Dc readError p deg S el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) :=
  near_bound_at_short_halves s n t M r dim height gp gm eu el levelNumerator translates dimR
    srcF srcG large hM hr hrv rank count reserve levelPay
    (long_height_budget_of_ceiling s n t M levelNumerator r dim height _ _ gp gm translates dimR el
      F G T W C S deg K p Dc readError k pCap capError a e hdeg hS hDc fullRank coverage places finite
      roots finitePaid paid payRead pay)

/-- **The main inequality `T ≤ W + 11·U`** at the computed places, the selected far cutoff and the
weight base, from the same hypotheses. -/
theorem near_scalar_of_completion_ceiling_at_short_halves (s : Inputs)
    (n t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W C S deg K p Dc readError k pCap capError : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Γ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (finite : Γ ⊢[PRAAx] finiteCapsPositive T C deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s n t M levelNumerator r dim height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm translates dimR T C S
      deg Dc capError k a e)
    (paid : Γ ⊢[PRAAx] ceilingPrecision Dc k r capError pCap a e)
    (payRead : Γ ⊢[PRAAx] readingPrecision Dc readError p)
    (pay : Γ ⊢[PRAAx] errorPrecision Dc readError p deg S el) :
    Γ ⊢[PRAAx] le (left s n t M) (right s n t M+num 11*loss s n t M) :=
  near_scalar_at_short_halves s n t M r dim height gp gm eu el levelNumerator translates dimR
    srcF srcG large hM hr hrv rank count reserve levelPay
    (long_height_budget_of_ceiling s n t M levelNumerator r dim height _ _ gp gm translates dimR el
      F G T W C S deg K p Dc readError k pCap capError a e hdeg hS hDc fullRank coverage places finite
      roots finitePaid paid payRead pay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinCeiling
