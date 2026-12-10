import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StripGridFar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorFinal

/-!
# RH from margins of the character tables on a grid inside the critical strip

Notation of `CutTransferFinal` and `RightHalfFloorFinal`: `n = t + 100` (`cutoff`),
`T = reportLT n`, the cutoffs `y ∈ {n, 2n}`, `J = reportJT 1 y`, the cut margin
`a/G = 15/(8·2^g)` (`G = gapDenominator T`), `W = stripWidth 1 J (J+8)`,
`M = charCap 18480 J`, `c = count 18480`, `C = costCap 18480 J`.

For each cutoff the data of the grid are terms `κ, Sg, lo, hi, m, D : PTm 1` (terms in the
variable `t` only; they do not depend on the length term of the stage):

* `Sg` the denominator of the grid, columns `lo ≤ i ≤ hi`, rows `j ≤ (J+2)·Sg` on both sides of
  the axis (the vertices `i/Sg ± (j/Sg)·√−1` in the chart of level `J`);
* `m/D` the margin, `κ` the stage of the nonprincipal tables.

## The stage chosen last

The grid schemas are needed at the principal stage `reportSplitStage 18480 J L` of ONE length
term, chosen here from the constants of the grid:

    `sizeLength y D  = 4779·C·(2·(D·M^c))`                       (the size condition of the cover),
    `stripLength y D = stageLength y + sizeLength y D`,
    `stageLength y   = T + cost 1 J · floorBound 1 J (J+8)`      (`RightHalfFloorFinal`).

Then `T ≤ L`, `8 ≤ L`, `cost·floorBound ≤ 2·L` (the payment of the right half) and
`4779·C·(2·D′) ≤ m·L` (because `1 ≤ m`, which follows from `room`) all hold for
`L = stripLength y D`; no hypothesis on `L` remains. `L` depends on `D` but not on `m`, `Sg`, `κ`,
`lo`, `hi`.

## Results

* `sizeLength`, `stripLength`, `strip_length_report`, `strip_length_eight`, `strip_length_paid`,
  `margin_numerator_positive` (`1 ≤ m` from `room`), `strip_length_size`.
* `strip_cut_of_length`: `HighStageCut unitContext n y 1 (reportSplitStage 1 J L) 15 (8·2^g)`
  for ANY length term `L ≥ stripLength y D`, from the two grid schemas at the stage of `L` and
  the side conditions `hSg`, `hD`, `hlo`, `hhi`, `room`; `strip_cut_at`: the case
  `L = stripLength y D`.
* `rh_of_strip_grid_at`: **`[] ⊢[PRAAx] RiemannIPRA.RH`** from these hypotheses at `y = n` and
  `y = 2n`, the schemas at the stage of `stripLength y D` only.
* `rh_of_strip_grid_eventually`: the same with the schemas given for every length term
  `L ≥ L₀`, `L₀` an arbitrary term for each cutoff (a meta-level `∀ L : PTm 1` with the premise
  `unitContext ⊢ L₀ ≤ L`; the constants `κ, Sg, lo, hi, m, D` do not depend on `L`). The stage
  is `L = stripLength y D + L₀`. This is the form for a producer whose margins hold from some
  stage on.
* `rh_of_strip_grid`: the same with the schemas given for EVERY length term `L` (a meta-level
  `∀ L : PTm 1`). It is an instance of `rh_of_strip_grid_at` and of
  `rh_of_strip_grid_eventually`.
* `rh_of_strip_grid_to_one`: the same with `hi = Sg` (columns up to `Re = 1`), where `hhi`
  holds trivially.

Discharged here: `hNj` (rows up to `(J+2)·Sg`, `GridCoverNearest.report_height`); `1 ≤ G`,
`16·T·15 ≤ G`; `100 ≤ n`; every condition on the length term.

Not proved here (explicit hypotheses, for each of the two cutoffs): the grid schemas `upper`,
`mirror` (the analytic input; their uniformity in the stage is the content of the quantifier
over `L`); `hSg : 40 ≤ Sg`; `hD : 1 ≤ D`; `hlo` (the leftmost column is within one step of the
lowered cut); `hhi` (the columns reach `1 − 1/W`); `room` (the grid is fine against the margin:
`2·((8·(10·M)·2)·(D·M^c)) ≤ m·Sg`, i.e. `320·M^(c+1)·D ≤ m·Sg`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridFinal

open_ipra
open LeanProofs.IPRA.Analysis
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GeneratedExponentTables (count)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardExclusion (rectS rectX rectU rect_geometry)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (cap_positive)
open RHLevelTowerBudget (costCap)
open RHLevelTowerChain (towerLevel)
open CutTransferCut (HighStageCut)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive)
open CutTransferFinal (rh_of_high_stage_cut)
open FloorFromMarginFactor (factor_denominator_positive)
open GridCoverNearest (report_height)
open GridCoverSchema (gridMargin gridMarginMirror)
open RightHalfFloorLine (stripWidth)
open RightHalfFloorRoot (floorBound)
open RightHalfFloorFinal (stageLength cutoff_large stage_length_report stage_length_eight
  stage_length_paid cut_margin)
open StripGridFar (high_stage_cut_of_strip_grid_length strip_columns_to_one)
open scoped Fm

/-! ### The length term of the stage -/

/-- The lower bound of the length term from the size condition of the covering:
`4779·C·(2·(D·M^c))`, `C = costCap 18480 J`, `M = charCap 18480 J`, `J = reportJT 1 y`. -/
def sizeLength (y D : PTm 1) : PTm 1 :=
  (num 4779*costCap towerLevel (reportJT one y))*
    (two*(D * pw (charCap towerLevel (reportJT one y)) (count towerLevel)))

/-- **The length term of the stage at the cutoff `y` for a grid with the margin denominator
`D`**: the sum of the lower bound of the right half (`stageLength y`) and of the lower bound of
the covering (`sizeLength y D`). -/
def stripLength (y D : PTm 1) : PTm 1 := stageLength y+sizeLength y D

/-- `reportLT n ≤ stripLength y D`. -/
theorem strip_length_report (y D : PTm 1) :
    unitContext ⊢[PRAAx] le (reportLT cutoff) (stripLength y D) :=
  le_trans (stage_length_report y) (le_add_right _ _)

/-- `8 ≤ stripLength y D`. -/
theorem strip_length_eight (y D : PTm 1) : unitContext ⊢[PRAAx] le (num 8) (stripLength y D) :=
  le_trans (stage_length_eight y) (le_add_right _ _)

/-- The stage payment of the right half: `cost 1 J · floorBound 1 J (J+8) ≤ 2·stripLength y D`. -/
theorem strip_length_paid (y D : PTm 1) :
    unitContext ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one (reportJT one y)*
        floorBound one (reportJT one y) (reportJT one y+num 8)) (two*stripLength y D) :=
  le_trans (stage_length_paid y) (mul_le_mul_left two (le_add_right _ _))

section Positive

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The numerator of the margin is positive**: `room` (`2·((8·(10·M)·2)·(D·M^c)) ≤ m·Sg`) and
`1 ≤ D` give `1 ≤ m`. -/
theorem margin_numerator_positive (J Sg m D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*two)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*Sg)) :
    Γ ⊢[PRAAx] le one m :=
  GaussianDominantScalarOrder.factor_positive_left m Sg
    (le_trans
      (Common.one_le_mul _ _ Common.one_le_two
        (Common.one_le_mul _ _
          (Common.one_le_mul _ _
            (Common.one_le_mul _ _ (Common.one_le_succ (num 7))
              (Common.one_le_mul _ _ (Common.one_le_succ (num 9)) (cap_positive towerLevel J)))
            Common.one_le_two)
          (factor_denominator_positive towerLevel J D hD)))
      room)

end Positive

/-- **The size condition of the covering at the chosen length**:
`4779·C·(2·(D·M^c)) ≤ m·stripLength y D`, from `1 ≤ m`. -/
theorem strip_length_size (y m D : PTm 1) (hm : unitContext ⊢[PRAAx] le one m) :
    unitContext ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (reportJT one y))*
        (two*(D * pw (charCap towerLevel (reportJT one y)) (count towerLevel))))
      (m*stripLength y D) :=
  le_trans (le_add_left (sizeLength y D) (stageLength y))
    (le_congr (one_mul (stripLength y D)) (.eqRefl _) (mul_le_mul_right (stripLength y D) hm))

/-! ### The cut at one cutoff -/

/-- **The cut of the stage of any length term `L ≥ stripLength y D` from the strip grid with
margins.** The grid has the denominator `Sg`, the columns `lo..hi`, the rows up to `(J+2)·Sg` on
both sides of the axis and the margin `m/D`; the schemas are needed at the stage of `L` only. -/
theorem strip_cut_of_length (y L κ Sg lo hi m D : PTm 1)
    (hL : unitContext ⊢[PRAAx] le (stripLength y D) L)
    (hSg : unitContext ⊢[PRAAx] le (num 40) Sg) (hD : unitContext ⊢[PRAAx] le one D)
    (hlo : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*lo+num 15*Sg))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*Sg)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhi : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one y) (reportJT one y+num 8)*Sg)
      (stripWidth one (reportJT one y) (reportJT one y+num 8)*hi+Sg))
    (room : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one y))*two)*
        (D * pw (charCap towerLevel (reportJT one y)) (count towerLevel)))) (m*Sg))
    (upper : unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi ((reportJT one y+two)*Sg) m D)
    (mirror : unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi ((reportJT one y+two)*Sg) m D) :
    HighStageCut unitContext cutoff y one (reportSplitStage one (reportJT one y) L) (num 15)
      (gapDenominator (reportLT cutoff)) := by
  have geometry := rect_geometry (Γ := unitContext) cutoff y one cutoff_large (le_refl one)
  have hT : unitContext ⊢[PRAAx] le one (reportLT cutoff) :=
    le_trans (Common.one_le_succ (num 7)) (report_length_paid cutoff cutoff_large)
  have h16 : unitContext ⊢[PRAAx] le one (num 16*reportLT cutoff) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 15)) hT
  have he : unitContext ⊢[PRAAx] le (num 15) (gapDenominator (reportLT cutoff)) :=
    le_trans (le_congr (one_mul (num 15)) (.eqRefl _) (mul_le_mul_right (num 15) h16)) cut_margin
  have hm := margin_numerator_positive (reportJT one y) Sg m D hD room
  exact high_stage_cut_of_strip_grid_length cutoff y L (num 15)
    (gapDenominator (reportLT cutoff)) κ Sg lo hi ((reportJT one y+two)*Sg) m D cutoff_large
    (le_trans (strip_length_eight y D) hL) (gap_denominator_positive _) cut_margin hSg hD hlo hhi
    (report_height Sg (reportJT one y) (gapDenominator (reportLT cutoff)) (rectS cutoff y one)
      (rectU cutoff y one) (num 15) geometry.andE₂.andE₂ he)
    room upper mirror (le_trans (strip_length_paid y D) (mul_le_mul_left two hL))
    (le_trans (strip_length_size y m D hm) (mul_le_mul_left m hL))

/-- **The cut of the stage of `stripLength y D` from the strip grid with margins.** -/
theorem strip_cut_at (y κ Sg lo hi m D : PTm 1)
    (hSg : unitContext ⊢[PRAAx] le (num 40) Sg) (hD : unitContext ⊢[PRAAx] le one D)
    (hlo : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*lo+num 15*Sg))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*Sg)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhi : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one y) (reportJT one y+num 8)*Sg)
      (stripWidth one (reportJT one y) (reportJT one y+num 8)*hi+Sg))
    (room : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one y))*two)*
        (D * pw (charCap towerLevel (reportJT one y)) (count towerLevel)))) (m*Sg))
    (upper : unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) (stripLength y D)) Sg lo hi
      ((reportJT one y+two)*Sg) m D)
    (mirror : unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) (stripLength y D)) Sg lo hi
      ((reportJT one y+two)*Sg) m D) :
    HighStageCut unitContext cutoff y one
      (reportSplitStage one (reportJT one y) (stripLength y D)) (num 15)
      (gapDenominator (reportLT cutoff)) :=
  strip_cut_of_length y (stripLength y D) κ Sg lo hi m D (le_refl _) hSg hD hlo hhi room upper
    mirror

/-! ### RH -/

/-- **`RiemannIPRA.RH` from margins of the character tables modulo 18480 on a grid inside the
critical strip, at the stage of one length term per cutoff.** For each cutoff `y ∈ {n, 2n}`
(`J = reportJT 1 y`): a grid of the denominator `Sg ≥ 40` with the columns `lo..hi`
(`lo/Sg ≤ 1/2 + 1/(16T) − 15/(8·2^g) + 1/Sg`, `hi/Sg ≥ 1 − 1/W`), the rows up to `(J+2)·Sg` on
both sides of the axis, and a margin `m/D` of the product table at the stage
`reportSplitStage 18480 J (stripLength y D)` with `320·M^(c+1)·D ≤ m·Sg`
(`room`). -/
theorem rh_of_strip_grid_at (κN SgN loN hiN mN DN κ2 Sg2 lo2 hi2 m2 D2 : PTm 1)
    -- the cutoff `n`
    (hSgN : unitContext ⊢[PRAAx] le (num 40) SgN) (hDN : unitContext ⊢[PRAAx] le one DN)
    (hloN : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*loN+num 15*SgN))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*SgN)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhiN : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*SgN)
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*hiN+SgN))
    (roomN : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one cutoff))*two)*
        (DN * pw (charCap towerLevel (reportJT one cutoff)) (count towerLevel)))) (mN*SgN))
    (upperN : unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one cutoff) κN
      (reportSplitStage towerLevel (reportJT one cutoff) (stripLength cutoff DN)) SgN loN hiN
      ((reportJT one cutoff+two)*SgN) mN DN)
    (mirrorN : unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one cutoff) κN
      (reportSplitStage towerLevel (reportJT one cutoff) (stripLength cutoff DN)) SgN loN hiN
      ((reportJT one cutoff+two)*SgN) mN DN)
    -- the cutoff `2n`
    (hSg2 : unitContext ⊢[PRAAx] le (num 40) Sg2) (hD2 : unitContext ⊢[PRAAx] le one D2)
    (hlo2 : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*lo2+num 15*Sg2))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*Sg2)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhi2 : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*Sg2)
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*hi2+Sg2))
    (room2 : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one (two*cutoff)))*two)*
        (D2 * pw (charCap towerLevel (reportJT one (two*cutoff))) (count towerLevel))))
      (m2*Sg2))
    (upper2 : unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one (two*cutoff)) κ2
      (reportSplitStage towerLevel (reportJT one (two*cutoff)) (stripLength (two*cutoff) D2))
      Sg2 lo2 hi2 ((reportJT one (two*cutoff)+two)*Sg2) m2 D2)
    (mirror2 : unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one (two*cutoff)) κ2
      (reportSplitStage towerLevel (reportJT one (two*cutoff)) (stripLength (two*cutoff) D2))
      Sg2 lo2 hi2 ((reportJT one (two*cutoff)+two)*Sg2) m2 D2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_high_stage_cut (stripLength cutoff DN) (stripLength (two*cutoff) D2)
    (strip_length_report cutoff DN) (strip_length_report (two*cutoff) D2)
    (strip_cut_at cutoff κN SgN loN hiN mN DN hSgN hDN hloN hhiN roomN upperN mirrorN)
    (strip_cut_at (two*cutoff) κ2 Sg2 lo2 hi2 m2 D2 hSg2 hD2 hlo2 hhi2 room2 upper2 mirror2)

/-- **`RiemannIPRA.RH` from margins of the character tables modulo 18480 on a grid inside the
critical strip, uniform in all sufficiently high stages.** For each cutoff the grid schemas are
given for every length term `L ≥ L₀` (`L₀` an arbitrary term, for instance the stage from which
the producer of the margins works) with constants `κ, Sg, lo, hi, m, D` that do not depend on
`L`; the stage is chosen inside the proof (`L = stripLength y D + L₀`). -/
theorem rh_of_strip_grid_eventually
    (L0N κN SgN loN hiN mN DN L02 κ2 Sg2 lo2 hi2 m2 D2 : PTm 1)
    -- the cutoff `n`
    (upperN : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L0N L) →
      (unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one cutoff) κN
        (reportSplitStage towerLevel (reportJT one cutoff) L) SgN loN hiN
        ((reportJT one cutoff+two)*SgN) mN DN))
    (mirrorN : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L0N L) →
      (unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one cutoff) κN
        (reportSplitStage towerLevel (reportJT one cutoff) L) SgN loN hiN
        ((reportJT one cutoff+two)*SgN) mN DN))
    (hSgN : unitContext ⊢[PRAAx] le (num 40) SgN) (hDN : unitContext ⊢[PRAAx] le one DN)
    (hloN : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*loN+num 15*SgN))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*SgN)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhiN : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*SgN)
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*hiN+SgN))
    (roomN : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one cutoff))*two)*
        (DN * pw (charCap towerLevel (reportJT one cutoff)) (count towerLevel)))) (mN*SgN))
    -- the cutoff `2n`
    (upper2 : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L02 L) →
      (unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one (two*cutoff)) κ2
        (reportSplitStage towerLevel (reportJT one (two*cutoff)) L) Sg2 lo2 hi2
        ((reportJT one (two*cutoff)+two)*Sg2) m2 D2))
    (mirror2 : ∀ L : PTm 1, (unitContext ⊢[PRAAx] le L02 L) →
      (unitContext ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one (two*cutoff)) κ2
        (reportSplitStage towerLevel (reportJT one (two*cutoff)) L) Sg2 lo2 hi2
        ((reportJT one (two*cutoff)+two)*Sg2) m2 D2))
    (hSg2 : unitContext ⊢[PRAAx] le (num 40) Sg2) (hD2 : unitContext ⊢[PRAAx] le one D2)
    (hlo2 : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*lo2+num 15*Sg2))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*Sg2)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhi2 : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*Sg2)
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*hi2+Sg2))
    (room2 : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one (two*cutoff)))*two)*
        (D2 * pw (charCap towerLevel (reportJT one (two*cutoff))) (count towerLevel))))
      (m2*Sg2)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_high_stage_cut (stripLength cutoff DN+L0N) (stripLength (two*cutoff) D2+L02)
    (le_trans (strip_length_report cutoff DN) (le_add_right _ _))
    (le_trans (strip_length_report (two*cutoff) D2) (le_add_right _ _))
    (strip_cut_of_length cutoff _ κN SgN loN hiN mN DN (le_add_right _ _) hSgN hDN hloN hhiN
      roomN (upperN _ (le_add_left L0N _)) (mirrorN _ (le_add_left L0N _)))
    (strip_cut_of_length (two*cutoff) _ κ2 Sg2 lo2 hi2 m2 D2 (le_add_right _ _) hSg2 hD2 hlo2
      hhi2 room2 (upper2 _ (le_add_left L02 _)) (mirror2 _ (le_add_left L02 _)))

/-- **`RiemannIPRA.RH` from margins of the character tables modulo 18480 on a grid inside the
critical strip, uniform in the stage.** The grid schemas are given for every length term `L`
with constants `κ, Sg, lo, hi, m, D` that do not depend on `L`; the stage is chosen inside the
proof (`L = stripLength y D`), so no condition on a length term remains. -/
theorem rh_of_strip_grid (κN SgN loN hiN mN DN κ2 Sg2 lo2 hi2 m2 D2 : PTm 1)
    -- the cutoff `n`
    (upperN : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one cutoff) κN
      (reportSplitStage towerLevel (reportJT one cutoff) L) SgN loN hiN
      ((reportJT one cutoff+two)*SgN) mN DN)
    (mirrorN : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMarginMirror towerLevel
      (reportJT one cutoff) κN (reportSplitStage towerLevel (reportJT one cutoff) L) SgN loN hiN
      ((reportJT one cutoff+two)*SgN) mN DN)
    (hSgN : unitContext ⊢[PRAAx] le (num 40) SgN) (hDN : unitContext ⊢[PRAAx] le one DN)
    (hloN : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*loN+num 15*SgN))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*SgN)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhiN : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*SgN)
      (stripWidth one (reportJT one cutoff) (reportJT one cutoff+num 8)*hiN+SgN))
    (roomN : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one cutoff))*two)*
        (DN * pw (charCap towerLevel (reportJT one cutoff)) (count towerLevel)))) (mN*SgN))
    -- the cutoff `2n`
    (upper2 : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMargin towerLevel
      (reportJT one (two*cutoff)) κ2 (reportSplitStage towerLevel (reportJT one (two*cutoff)) L)
      Sg2 lo2 hi2 ((reportJT one (two*cutoff)+two)*Sg2) m2 D2)
    (mirror2 : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMarginMirror towerLevel
      (reportJT one (two*cutoff)) κ2 (reportSplitStage towerLevel (reportJT one (two*cutoff)) L)
      Sg2 lo2 hi2 ((reportJT one (two*cutoff)+two)*Sg2) m2 D2)
    (hSg2 : unitContext ⊢[PRAAx] le (num 40) Sg2) (hD2 : unitContext ⊢[PRAAx] le one D2)
    (hlo2 : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*lo2+num 15*Sg2))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*Sg2)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (hhi2 : unitContext ⊢[PRAAx] le
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*Sg2)
      (stripWidth one (reportJT one (two*cutoff)) (reportJT one (two*cutoff)+num 8)*hi2+Sg2))
    (room2 : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one (two*cutoff)))*two)*
        (D2 * pw (charCap towerLevel (reportJT one (two*cutoff))) (count towerLevel))))
      (m2*Sg2)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_strip_grid_at κN SgN loN hiN mN DN κ2 Sg2 lo2 hi2 m2 D2 hSgN hDN hloN hhiN roomN
    (upperN _) (mirrorN _) hSg2 hD2 hlo2 hhi2 room2 (upper2 _) (mirror2 _)

/-- **The same with the columns up to `Re = 1`** (`hi = Sg`): the condition `hhi` holds
trivially. -/
theorem rh_of_strip_grid_to_one (κN SgN loN mN DN κ2 Sg2 lo2 m2 D2 : PTm 1)
    -- the cutoff `n`
    (upperN : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMargin towerLevel (reportJT one cutoff) κN
      (reportSplitStage towerLevel (reportJT one cutoff) L) SgN loN SgN
      ((reportJT one cutoff+two)*SgN) mN DN)
    (mirrorN : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMarginMirror towerLevel
      (reportJT one cutoff) κN (reportSplitStage towerLevel (reportJT one cutoff) L) SgN loN SgN
      ((reportJT one cutoff+two)*SgN) mN DN)
    (hSgN : unitContext ⊢[PRAAx] le (num 40) SgN) (hDN : unitContext ⊢[PRAAx] le one DN)
    (hloN : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*loN+num 15*SgN))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*SgN)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (roomN : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one cutoff))*two)*
        (DN * pw (charCap towerLevel (reportJT one cutoff)) (count towerLevel)))) (mN*SgN))
    -- the cutoff `2n`
    (upper2 : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMargin towerLevel
      (reportJT one (two*cutoff)) κ2 (reportSplitStage towerLevel (reportJT one (two*cutoff)) L)
      Sg2 lo2 Sg2 ((reportJT one (two*cutoff)+two)*Sg2) m2 D2)
    (mirror2 : ∀ L : PTm 1, unitContext ⊢[PRAAx] gridMarginMirror towerLevel
      (reportJT one (two*cutoff)) κ2 (reportSplitStage towerLevel (reportJT one (two*cutoff)) L)
      Sg2 lo2 Sg2 ((reportJT one (two*cutoff)+two)*Sg2) m2 D2)
    (hSg2 : unitContext ⊢[PRAAx] le (num 40) Sg2) (hD2 : unitContext ⊢[PRAAx] le one D2)
    (hlo2 : unitContext ⊢[PRAAx] le
      ((num 16*reportLT cutoff)*(gapDenominator (reportLT cutoff)*lo2+num 15*Sg2))
      ((num 8*reportLT cutoff+one)*(gapDenominator (reportLT cutoff)*Sg2)+
        (num 16*reportLT cutoff)*gapDenominator (reportLT cutoff)))
    (room2 : unitContext ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one (two*cutoff)))*two)*
        (D2 * pw (charCap towerLevel (reportJT one (two*cutoff))) (count towerLevel))))
      (m2*Sg2)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_strip_grid κN SgN loN SgN mN DN κ2 Sg2 lo2 Sg2 m2 D2 upperN mirrorN hSgN hDN hloN
    (strip_columns_to_one _ _) roomN upper2 mirror2 hSg2 hD2 hlo2 (strip_columns_to_one _ _) room2

#print axioms margin_numerator_positive
#print axioms strip_length_size
#print axioms strip_cut_of_length
#print axioms strip_cut_at
#print axioms rh_of_strip_grid_at
#print axioms rh_of_strip_grid_eventually
#print axioms rh_of_strip_grid
#print axioms rh_of_strip_grid_to_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridFinal
