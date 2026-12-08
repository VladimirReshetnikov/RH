import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ShortSideCapBudget

/-!
# The covolume cap of the join from the class-summed column caps

`TerminalJoinNamedCovolume.near_bound_of_named_covolume` derives the cofinal near bound from a lower
bound `covolumeFloor` and an upper bound `covolumeCap` on one named real `vol(point)`. Nothing
concluded `covolumeCap`. The short-side theorem
`TerminalStagedShortCovolumeComparison.short_volume_order_of_class_caps` concludes a bound of the same
shape for the determinant of the Gram matrix of the stacked filling rows of an exact rational
coordinate table `X`. Its conclusion is the formula `covolumeCap` at

    vol := constantF,   point := stackedDet F X c b N r,

and at the height, loss unit and amounts of the join (`H := height`, `loss := loss s n t M`,
`t := left s n t M`, `s := right s n t M`), by unfolding definitions: the denominator `Dc`, the point
and the exponent agree literally. Its hypothesis `budget` is the formula
`ShortSideCapBudget.shortBudget` at the per-column exponent `final`.

* `stackedDet`: the determinant term (a rational Gaussian code, read as a real by the constant name);
* `classCaps` (package A1): every selected column has squared norm at most `exp(intermediate/Dc)`;
* `cap_of_class_caps`: `covolumeCap` from `1 ≤ b`, `1 ≤ c`, `1 ≤ Dc`, the loss comparison
  `lossCost ≤ lossNum`, the short budget and the class caps;
* `near_bound_of_class_caps`: the cofinal near bound with `cap` replaced by these hypotheses.

Not proved here: the class caps (the size estimate of the source proof for the lifted columns, A1), the
loss comparison and the short budget (the local colengths summed to the prime-remainder amounts, A2),
and the floor, which must be stated for the same term `stackedDet F X c b N r` at the constant name
(C2 for the bound, C3 for the identification of the two determinants), together with the rank
fraction and the rounding reserve of the join.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapClass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameBounds (U)
open GaussianScalarDeterminant (scalarDet)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairedNearBound (nearSource)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalRowWeightedGram (weightedGram)
open TerminalSourceShortCovolume (sourceIntermediateCaps)
open TerminalSourceShortExponent (final intermediate lossCost)
open TerminalSourceShortNorm (stackedRows)
open TerminalStagedShortCovolumeComparison (short_volume_order_of_class_caps)
open TerminalJoinNearBound (left right loss rankFraction roundingReserve)
open TerminalJoinNamedCovolume (covolumeCap covolumeFloor near_bound_of_named_covolume)
open ShortSideCapBudget (shortBudget)

variable {Γ : List (Fm PTm 1)}

/-- The squared covolume of the `r` selected short columns as a term: the determinant of the
unit-weight Gram matrix of the stacked filling rows. `F` is the integral filling matrix (`b` rows per
class), `X` the exact rational table of Weyl coordinates of the columns in each of the `c` classes, and
`N` the number of Weyl coordinates. -/
def stackedDet (F X c b N r : PTm 1) : PTm 1 :=
  scalarDet (weightedGram (one : PTm 2) (stackedRows F X c b N r) (b*c) r zero) r

/-- **Class caps** (package A1). For every selected column `j < r`, the class-summed squared norm of
column `j` of the coordinate table `X` is at most `exp(a/Dc)` as a named real, with
`a = intermediate = main − remainder + 2·gain + 2·err + projection` the shortness exponent of the
source proof before its archimedean loss is absorbed. -/
def classCaps (F X c b N r Dc : PTm 1) (main remainder gain err projection : ZT 1) : Fm PTm 1 :=
  sourceIntermediateCaps constantF F X c b N r
    (U constantF (embed (normalize (intermediate main remainder gain err projection) Dc)))
    (embed (normalize (intermediate main remainder gain err projection) Dc))

/-- **The covolume cap of the join** for the determinant of the stacked rows, from the class caps, the
loss comparison and the short budget. -/
theorem cap_of_class_caps (s : Inputs) (n t M r height gp gm eu Dc F X c b N : PTm 1)
    (main remainder gain err bNum projection lossNum : ZT 1)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hLoss : Γ ⊢[PRAAx] zle (lossCost err bNum projection) lossNum)
    (budget : Γ ⊢[PRAAx] shortBudget s n t M r height gp gm eu
      (final main remainder gain err bNum lossNum))
    (caps : Γ ⊢[PRAAx] classCaps F X c b N r Dc main remainder gain err projection) :
    Γ ⊢[PRAAx] covolumeCap s constantF n t M r height gp gm eu (stackedDet F X c b N r) Dc :=
  short_volume_order_of_class_caps F X c b N r Dc height (loss s n t M) (left s n t M)
    (right s n t M) gp gm eu main remainder gain err bNum projection lossNum hb hc hDc hLoss budget
    caps

/-- **The cofinal near bound from the class caps.** `near_bound_of_named_covolume` with its hypothesis
`cap` replaced by the short-side hypotheses. The hypothesis `floor` is stated for the determinant of
the stacked rows read by the constant name: this is the common object of the two sides (C3). -/
theorem near_bound_of_class_caps (s : Inputs)
    (n t M r dim height gp gm eu el Dc F X c b N : PTm 1)
    (main remainder gain err bNum projection lossNum : ZT 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r dim)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (rank : Γ ⊢[PRAAx] rankFraction s n t r dim)
    (reserve : Γ ⊢[PRAAx] roundingReserve s n t M r eu el)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hLoss : Γ ⊢[PRAAx] zle (lossCost err bNum projection) lossNum)
    (budget : Γ ⊢[PRAAx] shortBudget s n t M r height gp gm eu
      (final main remainder gain err bNum lossNum))
    (caps : Γ ⊢[PRAAx] classCaps F X c b N r Dc main remainder gain err projection)
    (floor : Γ ⊢[PRAAx] covolumeFloor s constantF n t M r dim height gp gm el
      (stackedDet F X c b N r) Dc) :
    let x : PTm 1 := var 0
    let config := atNear s n t
    let f := originalSource config s.leftModulus
    let near := nearSource config n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x))
      (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x config f near D E
  exact near_bound_of_named_covolume s constantF n t M r dim height gp gm eu el
    (stackedDet F X c b N r) Dc srcF srcG large hM hr hrv hDc rank reserve floor
    (cap_of_class_caps s n t M r height gp gm eu Dc F X c b N main remainder gain err bNum
      projection lossNum hb hc hDc hLoss budget caps)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapClass
