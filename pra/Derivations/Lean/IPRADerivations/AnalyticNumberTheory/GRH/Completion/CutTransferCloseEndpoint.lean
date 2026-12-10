import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCloseRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCloseSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCounted

/-!
# `RiemannIPRA.RH` from the cut and the lower bound of a higher stage of the principal split

`CutTransferEndpoint.rh_of_high_stage_exclusion` derives `[] ⊢ RiemannIPRA.RH` from four named
hypotheses at each of the cutoffs `y ∈ {n, 2n}` (`n = t + 100`): `HighStageCut`, `TablesClose`,
`LowerAwayFromRoots`, `SizeRoom`. Two of them are derived in `CutTransferCloseRoot`
(`tables_close_at_root`) and `CutTransferCloseSize` (`size_room`), for every stage `k'` not below
the pinned stage. This module removes them from the endpoint.

Notation, for a modulus `q`, a scale `n₀` and a cutoff `y`: `J = reportJT q y`, `T = reportLT n₀`,
`k = pinnedStage n₀ y q = reportSplitStage q J T`, `β = majorantBits q J`, `k'` a stage, and the
constants of `CutTransferCloseSize`:

* `g = gapExponent T = separationPrecision T − 1`, with `32·T ≤ 2^g`;
* the distance `a/G = 15/(8·2^g)` (`gapDenominator T = 8·2^g`): the planar distance of two points
  of a chart `w ↦ c + (15/8)·w` whose chart distance is `2^(−g)`; it is at most `15/(256·T)`;
* `E = marginExponent q J T = β·(13 + 11·(g+1))`;
* the margin `m/D = (2^(2(k'+1)) − 2^E)/(2^E·2^(2(k'+1)))`
  (`marginNumerator q J T k'`, `marginDenominator q J T k'`);
* the closeness `e/F = 2·stageCost q J/2^(k+1)`.

## Results

* `root_exclusion_of_high_cut`: `RootExclusion Γ n₀ y q` from `HighStageCut Γ n₀ y q k' a G` and
  `LowerAwayFromRoots Γ n₀ y q k' a G m D` with the margin above, for `100 ≤ n₀`, `1 ≤ q`, `1 ≤ G`
  and `k ≤ k'`. The distance `a/G` is arbitrary here.
* `marked_cut_of_high_cut`: the same conclusion as `Γ ⊢ markedCut n₀ y q`.
* `counted_margin_at_chart`: `CutTransferCounted.counted_table_lower` at the separation exponent
  `g` and the numerator `marginNumerator`, for the stage `t = reportSplitStage q J L` of a length
  term `L ≥ max (8, T)`: the lower bound in the format of `LowerAwayFromRoots`, at a chart point.
* `rh_of_high_cut_and_lower_at`: `[] ⊢ RiemannIPRA.RH` from `HighStageCut` and
  `LowerAwayFromRoots` at the cutoffs `n` and `2n`, with arbitrary distances `aᵢ/Gᵢ`.
* `rh_of_high_cut_and_lower`: the same with `aᵢ/Gᵢ = 15/(8·2^g)`.
* `rh_of_high_length`: the same with the stages `kᵢ = reportSplitStage 1 Jᵢ Lᵢ` of two length terms
  `Lᵢ ≥ T`; the hypothesis `k ≤ kᵢ` is derived (`CutTransferCloseSize.stage_monotone`).

Not proved here (the two remaining named hypotheses, at each of the two cutoffs):

* `HighStageCut unitContext n y 1 k' 15 (8·2^g)`: every root of the principal split of the stage
  `k'` in the report rectangle enlarged by `15/(8·2^g)` on every side has real part at most
  `1/2 + 1/(16T) − 15/(8·2^g)`.
* `LowerAwayFromRoots unitContext n y 1 k' 15 (8·2^g) (marginNumerator 1 J T k')
  (marginDenominator 1 J T k')`: in the context of a crossed root `r` of the pinned stage right of
  the cut, if every root of the split of the stage `k'` is at distance at least `15/(8·2^g)` from
  `r`, then `|T_{k'+1}(r)| ≥ 1/2^E − 1/2^(2(k'+1))`.

The stage `k'` enters with one condition, `k ≤ k'`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCloseEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSelectedFactors (selectedRoots)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (resolutionT)
open PrincipalRightGridFormula (denominatorT)
open StageClosenessLater (stageCost)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardCut (markedCut)
open RHRootGuardExclusion (RootExclusion cut_of_exclusion)
open CutTransferCut (HighStageCut TablesClose LowerAwayFromRoots SizeRoom pinnedStage cut_transfer)
open CutTransferEndpoint (rh_of_high_stage_exclusion)
open CutTransferCounted (counted_table_lower)
open CutTransferCloseRoot (tables_close_at_root)
open CutTransferCloseSize (gapExponent marginExponent marginNumerator marginDenominator size_room
  margin_fits stage_monotone)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator of the distance `15/(8·2^g)`, `g = gapExponent T`. -/
def gapDenominator (T : PTm n) : PTm n := num 8*unit (gapExponent T)

/-- `1 ≤ 8·2^g`. -/
theorem gap_denominator_positive (T : PTm n) : Γ ⊢[PRAAx] le one (gapDenominator T) :=
  Common.one_le_mul _ _ (Common.one_le_succ (num 7)) (unit_positive _)

/-- `1 ≤ 2^E·2^(2(k'+1))`. -/
theorem margin_denominator_positive (q J T k' : PTm n) :
    Γ ⊢[PRAAx] le one (marginDenominator q J T k') :=
  Common.one_le_mul _ _ (unit_positive _) (unit_positive _)

/-! ### One cutoff -/

/-- **The root exclusion of the pinned stage from the cut and the lower bound of a stage `k'` not
below it.** The closeness of the two tables and the size inequality are derived. -/
theorem root_exclusion_of_high_cut (n₀ y q k' a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hG : Γ ⊢[PRAAx] le one G) (hk : Γ ⊢[PRAAx] le (pinnedStage n₀ y q) k')
    (excl : HighStageCut Γ n₀ y q k' a G)
    (low : LowerAwayFromRoots Γ n₀ y q k' a G
      (marginNumerator q (reportJT q y) (reportLT n₀) k')
      (marginDenominator q (reportJT q y) (reportLT n₀) k')) :
    RootExclusion Γ n₀ y q :=
  cut_transfer n₀ y q k' a G (two*stageCost q (reportJT q y)) (unit (succ (pinnedStage n₀ y q)))
    (marginNumerator q (reportJT q y) (reportLT n₀) k')
    (marginDenominator q (reportJT q y) (reportLT n₀) k') hn₀ hq hG (unit_positive _)
    (margin_denominator_positive _ _ _ _) excl (tables_close_at_root n₀ y q k' hn₀ hq hk) low
    (size_room n₀ y q k' hn₀ hq hk)

/-- **The crossed-root cut of the pinned stage from the cut and the lower bound of a stage `k'`
not below it.** -/
theorem marked_cut_of_high_cut (n₀ y q k' a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hG : Γ ⊢[PRAAx] le one G) (hk : Γ ⊢[PRAAx] le (pinnedStage n₀ y q) k')
    (excl : HighStageCut Γ n₀ y q k' a G)
    (low : LowerAwayFromRoots Γ n₀ y q k' a G
      (marginNumerator q (reportJT q y) (reportLT n₀) k')
      (marginDenominator q (reportJT q y) (reportLT n₀) k')) :
    Γ ⊢[PRAAx] markedCut n₀ y q :=
  cut_of_exclusion n₀ y q (root_exclusion_of_high_cut n₀ y q k' a G hn₀ hq hG hk excl low)

/-- **The counted margin in the format of `LowerAwayFromRoots`, at a chart point.** For a length
term `L ≥ 8` whose stage `t = reportSplitStage q J L` is not below the pinned stage, a row
`j ≤ 2·H·V` of its mesh and a canonical `w` with `|w| ≤ 4/5`: if every selected root is at chart
distance at least `2^(−g)` from `w`, then
`|T_{t+1}(chartPoint c w)| ≥ marginNumerator q J T t / marginDenominator q J T t`. -/
theorem counted_margin_at_chart (n₀ y q L j w : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (num 4) (num 5))
    (hk : Γ ⊢[PRAAx] le (pinnedStage n₀ y q) (reportSplitStage q (reportJT q y) L)) :
    let J := reportJT q y
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let c := vertexCenter J V H j
    let R := selectedRoots q J t c
    (Γ ⊢[PRAAx] le j (two*H*V)) →
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit (gapExponent (reportLT n₀)))) →
    (Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ t)) (chartPoint c w))
      (marginNumerator q J (reportLT n₀) t) (marginDenominator q J (reportLT n₀) t)) := by
  intro J H V t c R hj guard
  exact counted_table_lower q y L j w (gapExponent (reportLT n₀))
    (marginNumerator q J (reportLT n₀) t) hq hy hL hw hb hj guard
    (margin_fits n₀ y q t hn₀ hk)

/-! ### The endpoint -/

/-- **`RiemannIPRA.RH` from the cut and the lower bound of a higher stage, at arbitrary
distances.** At each of the cutoffs `y ∈ {n, 2n}` (`n = t + 100`): a stage `kᵢ` not below the
pinned stage, a distance `aᵢ/Gᵢ`, the cut of the stage `kᵢ` with the margin `aᵢ/Gᵢ`, and the lower
bound `1/2^E − 1/2^(2(kᵢ+1))` of the table of the stage `kᵢ` away from its roots. -/
theorem rh_of_high_cut_and_lower_at (k₁ a₁ G₁ k₂ a₂ G₂ : PTm 1)
    (hG₁ : unitContext ⊢[PRAAx] le one G₁) (hG₂ : unitContext ⊢[PRAAx] le one G₂)
    (hk₁ : unitContext ⊢[PRAAx] le (pinnedStage cutoff cutoff one) k₁)
    (hk₂ : unitContext ⊢[PRAAx] le (pinnedStage cutoff (two*cutoff) one) k₂)
    (exclN : HighStageCut unitContext cutoff cutoff one k₁ a₁ G₁)
    (lowN : LowerAwayFromRoots unitContext cutoff cutoff one k₁ a₁ G₁
      (marginNumerator one (reportJT one cutoff) (reportLT cutoff) k₁)
      (marginDenominator one (reportJT one cutoff) (reportLT cutoff) k₁))
    (excl2N : HighStageCut unitContext cutoff (two*cutoff) one k₂ a₂ G₂)
    (low2N : LowerAwayFromRoots unitContext cutoff (two*cutoff) one k₂ a₂ G₂
      (marginNumerator one (reportJT one (two*cutoff)) (reportLT cutoff) k₂)
      (marginDenominator one (reportJT one (two*cutoff)) (reportLT cutoff) k₂)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have big : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_high_stage_exclusion
    k₁ a₁ G₁ (two*stageCost one (reportJT one cutoff)) (unit (succ (pinnedStage cutoff cutoff one)))
    (marginNumerator one (reportJT one cutoff) (reportLT cutoff) k₁)
    (marginDenominator one (reportJT one cutoff) (reportLT cutoff) k₁)
    k₂ a₂ G₂ (two*stageCost one (reportJT one (two*cutoff)))
    (unit (succ (pinnedStage cutoff (two*cutoff) one)))
    (marginNumerator one (reportJT one (two*cutoff)) (reportLT cutoff) k₂)
    (marginDenominator one (reportJT one (two*cutoff)) (reportLT cutoff) k₂)
    hG₁ (unit_positive _) (margin_denominator_positive _ _ _ _)
    hG₂ (unit_positive _) (margin_denominator_positive _ _ _ _)
    exclN (tables_close_at_root cutoff cutoff one k₁ big (le_refl one) hk₁) lowN
    (size_room cutoff cutoff one k₁ big (le_refl one) hk₁)
    excl2N (tables_close_at_root cutoff (two*cutoff) one k₂ big (le_refl one) hk₂) low2N
    (size_room cutoff (two*cutoff) one k₂ big (le_refl one) hk₂)

/-- **`RiemannIPRA.RH` from the cut and the lower bound of a higher stage**, at the distance
`15/(8·2^g)`, `g = separationPrecision (reportLT n) − 1`: the planar distance of the chart
separation `2^(−g)` of the counted margin. -/
theorem rh_of_high_cut_and_lower (k₁ k₂ : PTm 1)
    (hk₁ : unitContext ⊢[PRAAx] le (pinnedStage cutoff cutoff one) k₁)
    (hk₂ : unitContext ⊢[PRAAx] le (pinnedStage cutoff (two*cutoff) one) k₂)
    (exclN : HighStageCut unitContext cutoff cutoff one k₁ (num 15)
      (gapDenominator (reportLT cutoff)))
    (lowN : LowerAwayFromRoots unitContext cutoff cutoff one k₁ (num 15)
      (gapDenominator (reportLT cutoff))
      (marginNumerator one (reportJT one cutoff) (reportLT cutoff) k₁)
      (marginDenominator one (reportJT one cutoff) (reportLT cutoff) k₁))
    (excl2N : HighStageCut unitContext cutoff (two*cutoff) one k₂ (num 15)
      (gapDenominator (reportLT cutoff)))
    (low2N : LowerAwayFromRoots unitContext cutoff (two*cutoff) one k₂ (num 15)
      (gapDenominator (reportLT cutoff))
      (marginNumerator one (reportJT one (two*cutoff)) (reportLT cutoff) k₂)
      (marginDenominator one (reportJT one (two*cutoff)) (reportLT cutoff) k₂)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_high_cut_and_lower_at k₁ (num 15) (gapDenominator (reportLT cutoff)) k₂ (num 15)
    (gapDenominator (reportLT cutoff)) (gap_denominator_positive _) (gap_denominator_positive _)
    hk₁ hk₂ exclN lowN excl2N low2N

/-- **`RiemannIPRA.RH` from the cut and the lower bound at the stages of two longer length
terms.** `Lᵢ ≥ reportLT n`; the stages are `kᵢ = reportSplitStage 1 Jᵢ Lᵢ`. -/
theorem rh_of_high_length (L₁ L₂ : PTm 1)
    (hL₁ : unitContext ⊢[PRAAx] le (reportLT cutoff) L₁)
    (hL₂ : unitContext ⊢[PRAAx] le (reportLT cutoff) L₂)
    (exclN : HighStageCut unitContext cutoff cutoff one
      (reportSplitStage one (reportJT one cutoff) L₁) (num 15) (gapDenominator (reportLT cutoff)))
    (lowN : LowerAwayFromRoots unitContext cutoff cutoff one
      (reportSplitStage one (reportJT one cutoff) L₁) (num 15) (gapDenominator (reportLT cutoff))
      (marginNumerator one (reportJT one cutoff) (reportLT cutoff)
        (reportSplitStage one (reportJT one cutoff) L₁))
      (marginDenominator one (reportJT one cutoff) (reportLT cutoff)
        (reportSplitStage one (reportJT one cutoff) L₁)))
    (excl2N : HighStageCut unitContext cutoff (two*cutoff) one
      (reportSplitStage one (reportJT one (two*cutoff)) L₂) (num 15)
      (gapDenominator (reportLT cutoff)))
    (low2N : LowerAwayFromRoots unitContext cutoff (two*cutoff) one
      (reportSplitStage one (reportJT one (two*cutoff)) L₂) (num 15)
      (gapDenominator (reportLT cutoff))
      (marginNumerator one (reportJT one (two*cutoff)) (reportLT cutoff)
        (reportSplitStage one (reportJT one (two*cutoff)) L₂))
      (marginDenominator one (reportJT one (two*cutoff)) (reportLT cutoff)
        (reportSplitStage one (reportJT one (two*cutoff)) L₂))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_high_cut_and_lower _ _
    (stage_monotone one (reportJT one cutoff) (reportLT cutoff) L₁ hL₁)
    (stage_monotone one (reportJT one (two*cutoff)) (reportLT cutoff) L₂ hL₂)
    exclN lowN excl2N low2N

#print axioms root_exclusion_of_high_cut
#print axioms marked_cut_of_high_cut
#print axioms counted_margin_at_chart
#print axioms rh_of_high_cut_and_lower_at
#print axioms rh_of_high_cut_and_lower
#print axioms rh_of_high_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCloseEndpoint
