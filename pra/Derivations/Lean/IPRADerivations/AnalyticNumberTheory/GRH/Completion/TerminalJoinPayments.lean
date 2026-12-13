import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScalarElevenProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCapsPositive
import IPRADerivations.Topology.CollisionScales

/-!
# The numerical payments of the completion ceiling at explicit values

`TerminalJoinCeiling.near_scalar_of_completion_ceiling_at_short_halves` derives the main inequality
`T ≤ W + 11·U` from named hypotheses. Three of them are numerical payments (package C4):

* `readingPrecision Dc readError p`: `2·Dc ≤ readError·2^p`;
* `errorPrecision Dc readError p deg S el`: `Dc + readError·2^p ≤ deg·S·el·2^p`;
* `ceilingPrecision Dc k r capError pCap a e`: `cost·Dc ≤ capError·2^pCap`, where `cost` is the cost of
  the logarithm of the exponential ceiling.

The reading error `readError` and the precision `p` occur in no other hypothesis of that theorem. This
module takes `readError = 1` and `p = 2·Dc`. Then the first payment holds because `2·Dc < 2^(2·Dc)`,
and the second follows from `2 ≤ deg·S·el`. The allowance `capError` also occurs in the finite-place
budget, where a smaller value is better. This module takes the quotient of `cost·Dc` by `2^pCap`,
plus one, which is the least admissible value or one more.

`payments_necessary` is the converse for the two reading payments: together with `1 ≤ Dc` they imply
`2 ≤ deg·S·el`, so the replacement loses nothing.

The positivity of the finite cap products (`finiteCapsPositive`) holds for every table, by
`TerminalCapsPositive.caps_positive`.

`near_scalar_of_completion_ceiling_paid` is the main inequality with these four hypotheses removed:
`readError` and `p` are gone, `capError` is `ceilingAllowance`, and the only new hypothesis is
`2 ≤ deg·S·el`. `scalar11_of_completion_ceiling_paid` is the same statement at the cutoff coordinate,
in the form `ScalarElevenCofinal.scalarAtCutoff11` that the endpoint consumes. The remaining
hypotheses (the guards, the selected family, the bookkeeping, and `scalarFullRank`,
`denominatorCoverage`, `primeCertificates`, `archimedeanRootCap`, `finitePlaceBudget`) are not proved
here.

The prime cutoff `C` is constrained from below only by `denominatorCoverage`. At the least admissible
value, `coverageCutoff`, one more than the denominator of the power of the norm, that hypothesis holds
by definition; `scalar11_of_completion_ceiling_covered` is the statement at this cutoff, with `C` and
`denominatorCoverage` removed. It asks for the prime certificates and the finite-place budget at that
cutoff, which is the smallest set of primes the product formula needs. The statements with a free
cutoff remain available when a simpler upper bound for the denominator is at hand.

Two bookkeeping hypotheses of `TerminalJoinNearBound` are treated in the same way. The level numerator
is bounded by `levelAllowance`, `ℓ ≤ U`; at `ℓ = U` this is an identity (`level_paid`). The rounding
error `eu` of the upper row is bounded by `roundingReserve`, `10·(eu+el) ≤ r·U`; some `eu` satisfies
it exactly when `10·el ≤ r·U` (`reserve_necessary`), and then the largest one is
`upperReserve = ⌊r·U/10⌋ − el` (`reserve_paid`). `scalar11_of_completion_ceiling_reserved` is the
witness at these two values, without `ℓ`, `eu` and the two hypotheses, and
`scalar11_of_completion_ceiling_minimal` is its case `el = 2`, where `2 ≤ deg·S·el` follows from
`1 ≤ deg` and `1 ≤ S` and the reserve reads `20 ≤ r·U`. In the height difference of the finite-place
budget `ℓ` and `eu` occur on the side of the larger term, as `v·(ℓ+U)`, through the completion cost,
and inside the positive volume half; that these are the most favourable admissible values is read
from those definitions and is not proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinPayments

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open RationalMonicFiniteHeight (primeCertificates)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalCompletionCeilingLogarithm (ceilingLogCost)
open TerminalCompletionExponential (completionExponent)
open TerminalJoinNearBound
open TerminalJoinCeiling
open NearRowsCofinal (cutoffCoordinate)
open ScalarElevenCofinal (scalarAtCutoff11)

variable {Γ : List (Fm PTm 1)}

/-- The precision at which one unit pays the reading of the logarithm. -/
def readingExponent (Dc : PTm 1) : PTm 1 := two*Dc

/-- The quotient of the ceiling cost at the denominator `Dc` by `2^pCap`, plus one. -/
def ceilingAllowance (Dc k r pCap : PTm 1) (a e : ZT 1) : PTm 1 :=
  succ (quo (ceilingLogCost Dc (completionExponent k r a e)*Dc) (unit pCap))

/-- `2·Dc ≤ 2^(2·Dc)`. -/
theorem reading_paid (Dc : PTm 1) :
    Γ ⊢[PRAAx] readingPrecision Dc one (readingExponent Dc) := by
  have h : Γ ⊢[PRAAx] lt (two*Dc) (pw two (two*Dc)) := Topology.CollisionScales.lt_pw_two _
  unfold readingPrecision readingExponent unit
  ipra_le! with [h]

/-- `Dc + 2^(2·Dc) ≤ deg·S·el·2^(2·Dc)` when `2 ≤ deg·S·el`. -/
theorem error_paid (Dc deg S el : PTm 1) (h : Γ ⊢[PRAAx] le two ((deg*S)*el)) :
    Γ ⊢[PRAAx] errorPrecision Dc one (readingExponent Dc) deg S el := by
  have b : Γ ⊢[PRAAx] lt (two*Dc) (pw two (two*Dc)) := Topology.CollisionScales.lt_pw_two _
  have m : Γ ⊢[PRAAx] le (two*pw two (two*Dc)) (((deg*S)*el)*pw two (two*Dc)) :=
    mul_le_mul_right _ h
  unfold errorPrecision readingExponent unit
  ipra_le! with [b,m]

/-- Conversely, the two reading payments force `2 ≤ deg·S·el` when `1 ≤ Dc`, whatever the reading
error and the precision are. So replacing them by this inequality loses nothing. -/
theorem payments_necessary {Dc readError p deg S el : PTm 1} (hDc : Γ ⊢[PRAAx] le one Dc)
    (payRead : Γ ⊢[PRAAx] readingPrecision Dc readError p)
    (pay : Γ ⊢[PRAAx] errorPrecision Dc readError p deg S el) :
    Γ ⊢[PRAAx] le two ((deg*S)*el) := by
  unfold readingPrecision at payRead
  unfold errorPrecision at pay
  ipra_rcases lt_or_le ((deg*S)*el) two as small | big with [hDc,payRead,pay]
  · have m : (lt ((deg*S)*el) two :: Γ) ⊢[PRAAx] le (((deg*S)*el)*unit p) (one*unit p) :=
      mul_le_mul_right _ (by ipra_le! with [small])
    ipra_rcases lt_or_le readError one as rz | rp with [hDc,payRead,pay,m]
    · have z : (lt readError one :: lt ((deg*S)*el) two :: Γ) ⊢[PRAAx]
          le (readError*unit p) (zero*unit p) :=
        mul_le_mul_right _ (by ipra_le! with [rz])
      ipra_le! with [z,payRead,hDc]
    · have w : (le one readError :: lt ((deg*S)*el) two :: Γ) ⊢[PRAAx]
          le (one*unit p) (readError*unit p) :=
        mul_le_mul_right _ rp
      ipra_le! with [w,m,pay,hDc]
  · exact big

/-- The ceiling cost is paid by the allowance. -/
theorem ceiling_paid (Dc k r pCap : PTm 1) (a e : ZT 1) :
    Γ ⊢[PRAAx] ceilingPrecision Dc k r (ceilingAllowance Dc k r pCap a e) pCap a e := by
  have u : Γ ⊢[PRAAx] unit pCap ≐ succ (monus (unit pCap) one) := by
    ipra_lc natEq (eq_add_of_le (unit_positive (Γ := Γ) pCap))
  have d := div_mod_at (x := ceilingLogCost Dc (completionExponent k r a e)*Dc) u
  unfold ceilingPrecision ceilingAllowance
  ipra_le! with [d.andE₁,d.andE₂]

/-- **The main inequality `T ≤ W + 11·U` with the numerical payments removed.** The hypotheses are
those of `TerminalJoinCeiling.near_scalar_of_completion_ceiling_at_short_halves` without the three
payments. The finite-place budget is taken at the allowance `ceilingAllowance`, and `2 ≤ deg·S·el`
replaces the reading payments. -/
theorem near_scalar_of_completion_ceiling_paid (s : Inputs)
    (n t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W C S deg K Dc k pCap : PTm 1) (a e : ZT 1)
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
    (hel : Γ ⊢[PRAAx] le two ((deg*S)*el))
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Γ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s n t M levelNumerator r dim height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm translates dimR T C S
      deg Dc (ceilingAllowance Dc k r pCap a e) k a e) :
    Γ ⊢[PRAAx] le (left s n t M) (right s n t M+num 11*loss s n t M) :=
  near_scalar_of_completion_ceiling_at_short_halves s n t M r dim height gp gm eu el levelNumerator
    translates dimR F G T W C S deg K (readingExponent Dc) Dc one k pCap
    (ceilingAllowance Dc k r pCap a e) a e srcF srcG large hM hr hrv rank count reserve levelPay
    hdeg hS hDc fullRank coverage places (TerminalCapsPositive.caps_positive T C deg) roots finitePaid
    (ceiling_paid Dc k r pCap a e) (reading_paid Dc) (error_paid Dc deg S el hel)

/-- **The witness `scalarAtCutoff11` of the endpoint** from the same hypotheses at the cutoff
coordinate. -/
theorem scalar11_of_completion_ceiling_paid (s : Inputs)
    (t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W C S deg K Dc k pCap : PTm 1) (a e : ZT 1)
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
    (hel : Γ ⊢[PRAAx] le two ((deg*S)*el))
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (coverage : Γ ⊢[PRAAx] denominatorCoverage F G C S deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W C S deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s cutoffCoordinate t M levelNumerator r dim height
      (shortPosHalf s cutoffCoordinate t M r height gp eu) (shortNegHalf s cutoffCoordinate t M r gm)
      gp gm translates dimR T C S deg Dc (ceilingAllowance Dc k r pCap a e) k a e) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  ScalarElevenProducer.scalar11_of_main s t M
    (near_scalar_of_completion_ceiling_paid s cutoffCoordinate t M r dim height gp gm eu el
      levelNumerator translates dimR F G T W C S deg K Dc k pCap a e srcF srcG large hM hr hrv rank
      count reserve levelPay hdeg hS hDc hel fullRank coverage places roots finitePaid)

/-- One more than the denominator of the `S`-th power of the norm: the least cutoff that covers
it. -/
def coverageCutoff (F G S deg : PTm 1) : PTm 1 :=
  succ (RationalSupMetric.denominatorOf
    (RationalScalarPowerGaussianEmbedding.power (RationalMonicScalarNorm.norm F G deg) S))

/-- The coverage hypothesis holds at the least cutoff. -/
theorem coverage_paid (F G S deg : PTm 1) :
    Γ ⊢[PRAAx] denominatorCoverage F G (coverageCutoff F G S deg) S deg := by
  unfold denominatorCoverage coverageCutoff
  ipra_le!

/-- **The witness `scalarAtCutoff11` at the least prime cutoff.** The hypotheses of
`scalar11_of_completion_ceiling_paid` without the cutoff and its coverage; the prime certificates and
the finite-place budget are taken at `coverageCutoff`. -/
theorem scalar11_of_completion_ceiling_covered (s : Inputs)
    (t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (F G T W S deg K Dc k pCap : PTm 1) (a e : ZT 1)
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
    (hel : Γ ⊢[PRAAx] le two ((deg*S)*el))
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W (coverageCutoff F G S deg) S deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s cutoffCoordinate t M levelNumerator r dim height
      (shortPosHalf s cutoffCoordinate t M r height gp eu) (shortNegHalf s cutoffCoordinate t M r gm)
      gp gm translates dimR T (coverageCutoff F G S deg) S deg Dc (ceilingAllowance Dc k r pCap a e)
      k a e) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  scalar11_of_completion_ceiling_paid s t M r dim height gp gm eu el levelNumerator translates dimR
    F G T W (coverageCutoff F G S deg) S deg K Dc k pCap a e srcF srcG large hM hr hrv rank count
    reserve levelPay hdeg hS hDc hel fullRank (coverage_paid F G S deg) places roots finitePaid

/-- The level allowance holds at the loss unit itself. -/
theorem level_paid (s : Inputs) (n t M : PTm 1) :
    Γ ⊢[PRAAx] levelAllowance s n t M (loss s n t M) := by
  unfold levelAllowance
  exact le_refl _

/-- The largest rounding error of the upper row that the reserve admits next to `el`. -/
def upperReserve (s : Inputs) (n t M r el : PTm 1) : PTm 1 :=
  monus (quo (r*loss s n t M) (num 10)) el

/-- The reserve at the largest upper rounding error, when ten times `el` fits in `r` loss units. -/
theorem reserve_paid (s : Inputs) (n t M r el : PTm 1)
    (h : Γ ⊢[PRAAx] le (num 10*el) (r*loss s n t M)) :
    Γ ⊢[PRAAx] roundingReserve s n t M r (upperReserve s n t M r el) el := by
  have ten : Γ ⊢[PRAAx] num 10 ≐ succ (num 9) := .eqRefl _
  have d := div_mod_at (x := r*loss s n t M) ten
  unfold roundingReserve upperReserve
  ipra_rcases lt_or_le (quo (r*loss s n t M) (num 10)) el as small | big with [h,d]
  · have z : _ ⊢[PRAAx] monus (quo (r*loss s n t M) (num 10)) el ≐ zero := le_of_lt small
    ipra_le! with [z,h]
  · ipra_le! with [eq_add_of_le big,d.andE₁]

/-- Conversely the reserve, for any upper rounding error, gives `10·el ≤ r·U`. -/
theorem reserve_necessary {s : Inputs} {n t M r eu el : PTm 1}
    (h : Γ ⊢[PRAAx] roundingReserve s n t M r eu el) :
    Γ ⊢[PRAAx] le (num 10*el) (r*loss s n t M) := by
  unfold roundingReserve at h
  ipra_le! with [h]

/-- **The witness `scalarAtCutoff11` at the largest level numerator and upper rounding error.** The
hypotheses of `scalar11_of_completion_ceiling_covered` without the level numerator, the upper rounding
error and their two bounds; `10·el ≤ r·U` replaces the reserve. -/
theorem scalar11_of_completion_ceiling_reserved (s : Inputs)
    (t M r dim height gp gm el translates dimR : PTm 1)
    (F G T W S deg K Dc k pCap : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r dim)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t M translates dimR dim)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hel : Γ ⊢[PRAAx] le two ((deg*S)*el))
    (hres : Γ ⊢[PRAAx] le (num 10*el) (r*loss s cutoffCoordinate t M))
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W (coverageCutoff F G S deg) S deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s cutoffCoordinate t M (loss s cutoffCoordinate t M)
      r dim height
      (shortPosHalf s cutoffCoordinate t M r height gp (upperReserve s cutoffCoordinate t M r el))
      (shortNegHalf s cutoffCoordinate t M r gm)
      gp gm translates dimR T (coverageCutoff F G S deg) S deg Dc (ceilingAllowance Dc k r pCap a e)
      k a e) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t M :=
  scalar11_of_completion_ceiling_covered s t M r dim height gp gm
    (upperReserve s cutoffCoordinate t M r el) el (loss s cutoffCoordinate t M) translates dimR
    F G T W S deg K Dc k pCap a e srcF srcG large hM hr hrv rank count
    (reserve_paid s cutoffCoordinate t M r el hres) (level_paid s cutoffCoordinate t M)
    hdeg hS hDc hel fullRank places roots finitePaid

/-- **The same at `el = 2`.** Then `2 ≤ deg·S·el` follows from `1 ≤ deg` and `1 ≤ S`, and the reserve
is `20 ≤ r·U`. -/
theorem scalar11_of_completion_ceiling_minimal (s : Inputs)
    (t M r dim height gp gm translates dimR : PTm 1)
    (F G T W S deg K Dc k pCap : PTm 1) (a e : ZT 1)
    (srcF : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] PrimeRemainderCenterName.source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r dim)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t M translates dimR dim)
    (hdeg : Γ ⊢[PRAAx] le one deg) (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hU : Γ ⊢[PRAAx] le (num 20) (r*loss s cutoffCoordinate t M))
    (fullRank : Γ ⊢[PRAAx] scalarFullRank F G deg)
    (places : Γ ⊢[PRAAx] primeCertificates F G T W (coverageCutoff F G S deg) S deg)
    (roots : Γ ⊢[PRAAx] archimedeanRootCap F G deg K Dc k r pCap a e)
    (finitePaid : Γ ⊢[PRAAx] finitePlaceBudget s cutoffCoordinate t M (loss s cutoffCoordinate t M)
      r dim height
      (shortPosHalf s cutoffCoordinate t M r height gp (upperReserve s cutoffCoordinate t M r two))
      (shortNegHalf s cutoffCoordinate t M r gm)
      gp gm translates dimR T (coverageCutoff F G S deg) S deg Dc (ceilingAllowance Dc k r pCap a e)
      k a e) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t M := by
  have m : Γ ⊢[PRAAx] le (one*two) ((deg*S)*two) :=
    mul_le_mul_right _ (Common.one_le_mul deg S hdeg hS)
  exact scalar11_of_completion_ceiling_reserved s t M r dim height gp gm two translates dimR
    F G T W S deg K Dc k pCap a e srcF srcG large hM hr hrv rank count hdeg hS hDc
    (by ipra_le! with [m]) (by ipra_le! with [hU]) fullRank places roots finitePaid

#print axioms reading_paid
#print axioms error_paid
#print axioms ceiling_paid
#print axioms payments_necessary
#print axioms near_scalar_of_completion_ceiling_paid
#print axioms scalar11_of_completion_ceiling_paid
#print axioms scalar11_of_completion_ceiling_covered
#print axioms reserve_necessary
#print axioms scalar11_of_completion_ceiling_reserved
#print axioms scalar11_of_completion_ceiling_minimal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinPayments
