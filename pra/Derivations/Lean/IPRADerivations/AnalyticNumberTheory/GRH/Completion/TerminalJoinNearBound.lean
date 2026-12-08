import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinComparison

/-!
# The cofinal near bound from the arithmetic height budget

`PrimeRemainderCofinalPlaces.near_bound_with_computed_places` derives the cofinal near bound
`n^t · E^(2t) ≤ D^(2t) · n` from the two source guards, the cutoff floor, `1 ≤ M`, `1 ≤ r ≤ dim` and
the terminal comparison at the computed places. This module composes it with the join of
`TerminalJoinComparison`, at the arguments that the consumer fixes:

* `placeCount = length (fixedPlaces s n t)` fixed places out of `totalPlaceCount n`,
* `farCutoff`, the selected far cutoff `N` of the paired window at the near configuration,
* `base = weightBase q N`, the weight base `b` at the conductor `q` (the level of the rank fraction),
* `baseLogNum / baseLogDen`, the arithmetic logarithm of `b` (`logNumerator M q N`,
  `logDenominator M N`),
* `left`, `right`, `loss`: the amounts `T`, `W` and the loss unit `U` at these arguments and at the
  near rank `nearRank n`,
* `charge`: the index charge `τ·dimR·(φ(q)·c·logB³·logDen)·(D·u·F·G)` of `τ` translates.

What the determinant branch owes is named, one formula per input (the work packages are those of
`grh_ipra_proof_plan/generated/work_packages.tex`):

* `rankFraction` (B2): `(2N²b)·dim ≤ (2N²b+1)·r`;
* `translateCount` (B2): `τ·dimR·logDen ≤ 3·dim·logB`;
* `roundingReserve` (C4): `10·(eu+el) ≤ r·U`;
* `levelAllowance` (C2): `ℓ ≤ U`;
* `shortVolumeRow` (A1, A2, C3): the upper volume row at the halves `vp`, `vm`;
* `longHeightBudget` (C2, with C0, C1; C3 for the halves): the arithmetic height budget at the same
  halves and at the index charge.

Theorems, all for arbitrary terms in an arbitrary context of one free variable:

* `near_terminal_of_height_budget`: the terminal comparison at the consumer's arguments;
* `near_bound_of_height_budget`: the cofinal near bound from the public guards, `1 ≤ r ≤ dim` and the
  six formulas above;
* `near_bound_at_short_halves`: the same at the volume halves `shortPosHalf`, `shortNegHalf` of the
  short exponent, where `shortVolumeRow` is an identity and five formulas remain;
* `near_scalar_of_height_budget`, `near_scalar_at_short_halves`: the main inequality
  `T ≤ W + 11·U` from the same hypotheses. The positivity of the far cutoff and `5 ≤ b` are derived
  from the public guards.

None of the six formulas is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinNearBound

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (weightBase)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces
  (cutoffWithPlaces fixedPlaces fixed_place_ratio near_bound_with_computed_places radix_room
    totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff terminalComparisons)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalSignedComparison (upperVolume)
open TerminalLongFormBudget (rankFactor heightBudget)
open TerminalScalarReduction (leftAmount rightAmount lossUnit)
open TerminalJoinComparison
  (shortNegAt shortPosAt terminalIndexCharge terminal_at_short_halves terminal_of_height_budget)

variable {Γ : List (Fm PTm 1)}

/-! ## The arguments fixed by the consumer -/

/-- The number `u` of fixed places selected at the near scale. -/
def placeCount (s : Inputs) (n t : PTm 1) : PTm 1 := length (fixedPlaces s n t)

/-- The selected far cutoff `N` of the paired window at the near configuration and the computed
places. -/
def farCutoff (s : Inputs) (n t : PTm 1) : PTm 1 :=
  selectedCutoff (atNear s n t) (placeCount s n t) (totalPlaceCount n)

/-- The weight base `b` at the conductor and the far cutoff: the level of the rank fraction. -/
def base (s : Inputs) (n t : PTm 1) : PTm 1 :=
  weightBase (conductor s.leftModulus n) (farCutoff s n t)

/-- The numerator `logB` of the arithmetic logarithm of the weight base. -/
def baseLogNum (s : Inputs) (n t M : PTm 1) : PTm 1 :=
  logNumerator M (conductor s.leftModulus n) (farCutoff s n t)

/-- The denominator `logDen` of the arithmetic logarithm of the weight base. -/
def baseLogDen (s : Inputs) (n t M : PTm 1) : PTm 1 := logDenominator M (farCutoff s n t)

/-- The left amount `T`: the positive near remainder with the negative far remainders, cleared. -/
def left (s : Inputs) (n t M : PTm 1) : PTm 1 :=
  leftAmount (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n) (baseLogDen s n t M)

/-- The right amount `W`: the negative near remainder with the positive far remainders, cleared. -/
def right (s : Inputs) (n t M : PTm 1) : PTm 1 :=
  rightAmount (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n) (baseLogDen s n t M)

/-- The loss unit `U = (φ(q)·c·logB⁴)·(D·u·F·G)`. -/
def loss (s : Inputs) (n t M : PTm 1) : PTm 1 :=
  lossUnit (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (baseLogNum s n t M)

/-- The index charge of `translates` translates of ramified source dimension `dimR`:
`translates·dimR·(φ(q)·c·logB³·logDen)·(D·u·F·G)`, one factor `logB/logDen` below the loss unit per
translate and source dimension. -/
def charge (s : Inputs) (n t M translates dimR : PTm 1) : PTm 1 :=
  terminalIndexCharge (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (baseLogNum s n t M)
    (baseLogDen s n t M) translates dimR

/-- The positive volume half of the short exponent, `r·height + r·W + r·U + 2r·gp + eu`. -/
def shortPosHalf (s : Inputs) (n t M r height gp eu : PTm 1) : PTm 1 :=
  shortPosAt (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n) (baseLogNum s n t M)
    (baseLogDen s n t M) r height gp eu

/-- The negative volume half of the short exponent, `r·T + 2r·gm`. -/
def shortNegHalf (s : Inputs) (n t M r gm : PTm 1) : PTm 1 :=
  shortNegAt (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n) (baseLogDen s n t M)
    r gm

/-! ## What the determinant branch owes -/

/-- **Rank fraction** (package B2). `(2N²b)·dim ≤ (2N²b+1)·r`: the selected independent family of
translated target forms, of size `r`, misses at most the fraction `1/(2N²b+1)` of the target
dimension `dim`, at the far cutoff `N` and the weight base `b`. -/
def rankFraction (s : Inputs) (n t r dim : PTm 1) : Fm PTm 1 :=
  le (rankFactor (farCutoff s n t) (base s n t)*dim) ((rankFactor (farCutoff s n t) (base s n t)+one)*r)

/-- **Translate count** (package B2). `translates·dimR·logDen ≤ 3·dim·logB`: the same selected family
uses at most `3·log b` ramified source dimensions per target dimension, `log b = logB/logDen`. It pays
the index charge with three loss units per target dimension. -/
def translateCount (s : Inputs) (n t M translates dimR dim : PTm 1) : Fm PTm 1 :=
  le (translates*dimR*baseLogDen s n t M) (num 3*dim*baseLogNum s n t M)

/-- **Rounding reserve** (package C4). `10·(eu+el) ≤ r·U`: the rounding errors `eu`, `el` of the two
volume rows, at the common denominator, fit in a tenth of `r` loss units. -/
def roundingReserve (s : Inputs) (n t M r eu el : PTm 1) : Fm PTm 1 :=
  le (num 10*(eu+el)) (r*loss s n t M)

/-- **Level allowance** (package C2). `ℓ ≤ U`: the level numerator `ℓ` (the cleared charge of one
auxiliary completion column per unit of the rank factor, and of the level per target dimension) is at
most one loss unit. -/
def levelAllowance (s : Inputs) (n t M levelNumerator : PTm 1) : Fm PTm 1 :=
  le levelNumerator (loss s n t M)

/-- **Short-side volume row** (packages A1, A2 for the bound, C3 for the halves).
`vp + r·T + 2r·gm ≤ vm + r·height + r·W + r·U + 2r·gp + eu`: the signed logarithmic covolume
`vp − vm` of the selected family of `r` short projected columns is at most the short-form exponent,
with the local colengths summed to the amounts `T`, `W`. -/
def shortVolumeRow (s : Inputs) (n t M r height vp vm gp gm eu : PTm 1) : Fm PTm 1 :=
  upperVolume r height (loss s n t M) (left s n t M) (right s n t M) vp vm gp gm eu

/-- **Long-side height budget** (package C2, using C0 and C1; C3 for the halves).
`dim·height + 2r·gp + vm ≤ vp + 2·charge + completionCost + dim·(ℓ + U) + 2r·gm + el`: the product
formula for the nonzero norm of the integral completion of the same family, before the index, the
auxiliary completion and the level allowances are paid. The halves `vp`, `vm` must be those of
`shortVolumeRow`. -/
def longHeightBudget (s : Inputs)
    (n t M levelNumerator r dim height vp vm gp gm translates dimR el : PTm 1) : Fm PTm 1 :=
  heightBudget (farCutoff s n t) (base s n t) levelNumerator r dim height (loss s n t M) vp vm gp gm
    (charge s n t M translates dimR) el

/-! ## The join at the consumer's arguments -/

/-- The terminal comparison at the arguments of `near_bound_with_computed_places`. -/
theorem near_terminal_of_height_budget (s : Inputs)
    (n t M r dim height vp vm gp gm eu el levelNumerator translates dimR : PTm 1)
    (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (upper : Γ ⊢[PRAAx] shortVolumeRow s n t M r height vp vm gp gm eu)
    (budget : Γ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height vp vm gp gm translates
      dimR el) :
    Γ ⊢[PRAAx] terminalComparisons (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n)
      (baseLogNum s n t M) (baseLogDen s n t M) r dim (base s n t) height vp vm gp gm eu el :=
  terminal_of_height_budget (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n)
    (baseLogNum s n t M) (baseLogDen s n t M) r dim (base s n t) height vp vm gp gm eu el
    levelNumerator translates dimR hrv rank reserve upper levelPay count budget

/-- The terminal comparison at the arguments of `near_bound_with_computed_places` and at the halves of
the short exponent. -/
theorem near_terminal_at_short_halves (s : Inputs)
    (n t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (budget : Γ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm translates dimR el) :
    Γ ⊢[PRAAx] terminalComparisons (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n)
      (baseLogNum s n t M) (baseLogDen s n t M) r dim (base s n t) height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm eu el :=
  terminal_at_short_halves (atNear s n t) (placeCount s n t) (totalPlaceCount n) n (nearRank n)
    (baseLogNum s n t M) (baseLogDen s n t M) r dim (base s n t) height gp gm eu el
    levelNumerator translates dimR hrv rank reserve levelPay count budget

/-- **The cofinal near bound from the arithmetic height budget.** Beyond the cutoff floor, the
positive part `E` of the centred near remainder satisfies `n^t · E^(2t) ≤ D^(2t) · n`, given a
selected family of size `1 ≤ r ≤ dim` with its rank fraction and translate count, the rounding
reserve, the level allowance, the short-side volume row and the long-side height budget at the same
volume halves. -/
theorem near_bound_of_height_budget (s : Inputs)
    (n t M r dim height vp vm gp gm eu el levelNumerator translates dimR : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (upper : Γ ⊢[PRAAx] shortVolumeRow s n t M r height vp vm gp gm eu)
    (budget : Γ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height vp vm gp gm translates
      dimR el) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  exact near_bound_with_computed_places s n t M r dim height vp vm gp gm eu el srcF srcG large hM hr
    hrv (near_terminal_of_height_budget s n t M r dim height vp vm gp gm eu el levelNumerator
      translates dimR hrv rank count reserve levelPay upper budget)

/-- **The cofinal near bound with no short-side hypothesis.** The same at the volume halves of the
short exponent: the upper volume row is an identity there, and the whole determinant content is the
height budget at these halves. -/
theorem near_bound_at_short_halves (s : Inputs)
    (n t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (budget : Γ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm translates dimR el) :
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
    (near_terminal_at_short_halves s n t M r dim height gp gm eu el levelNumerator translates dimR
      hrv rank count reserve levelPay budget)

/-! ## The main inequality at the consumer's arguments -/

/-- The far cutoff is positive and the weight base is at least five, from the public guards. -/
theorem far_cutoff_and_base (s : Inputs) (n t M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le one (farCutoff s n t) ⋏ le (num 5) (base s n t) := by
  have baseLarge : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s n t baseLarge (radix_room s n t large)
  have scales := selected_scale_separation s n t (placeCount s n t) (totalPlaceCount n)
    (atNear s n t).geometry.scale M srcF srcG baseLarge ratio.andE₁ (le_refl _) ratio.andE₂ hM
  exact .andI (le_trans (pw_one_le scales.andE₁ (num 1000000)) scales.andE₂.andE₁)
    scales.andE₂.andE₂.andE₂.andE₁

/-- **The main inequality `T ≤ W + 11·U`** at the computed places, the selected far cutoff and the
weight base, from the public guards and the six formulas owed by the determinant branch. -/
theorem near_scalar_of_height_budget (s : Inputs)
    (n t M r dim height vp vm gp gm eu el levelNumerator translates dimR : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (upper : Γ ⊢[PRAAx] shortVolumeRow s n t M r height vp vm gp gm eu)
    (budget : Γ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height vp vm gp gm translates
      dimR el) :
    Γ ⊢[PRAAx] le (left s n t M) (right s n t M+num 11*loss s n t M) := by
  have guards := far_cutoff_and_base s n t M srcF srcG large hM
  exact TerminalScalarReduction.scalar_of_terminal (atNear s n t) (placeCount s n t)
    (totalPlaceCount n) n (nearRank n) (baseLogNum s n t M) (baseLogDen s n t M) r dim (base s n t)
    height vp vm gp gm eu el hr hrv guards.andE₁ guards.andE₂
    (near_terminal_of_height_budget s n t M r dim height vp vm gp gm eu el levelNumerator
      translates dimR hrv rank count reserve levelPay upper budget)

/-- The main inequality `T ≤ W + 11·U` with no short-side hypothesis, from the height budget at the
halves of the short exponent. -/
theorem near_scalar_at_short_halves (s : Inputs)
    (n t M r dim height gp gm eu el levelNumerator translates dimR : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (count : Γ ⊢[PRAAx] translateCount s n t M translates dimR dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (levelPay : Γ ⊢[PRAAx] levelAllowance s n t M levelNumerator)
    (budget : Γ ⊢[PRAAx] longHeightBudget s n t M levelNumerator r dim height
      (shortPosHalf s n t M r height gp eu) (shortNegHalf s n t M r gm) gp gm translates dimR el) :
    Γ ⊢[PRAAx] le (left s n t M) (right s n t M+num 11*loss s n t M) := by
  have guards := far_cutoff_and_base s n t M srcF srcG large hM
  exact TerminalScalarReduction.scalar_of_terminal (atNear s n t) (placeCount s n t)
    (totalPlaceCount n) n (nearRank n) (baseLogNum s n t M) (baseLogDen s n t M) r dim (base s n t)
    height _ _ gp gm eu el hr hrv guards.andE₁ guards.andE₂
    (near_terminal_at_short_halves s n t M r dim height gp gm eu el levelNumerator translates dimR
      hrv rank count reserve levelPay budget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJoinNearBound
