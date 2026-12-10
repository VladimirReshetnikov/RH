import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverCut

/-!
# The covering of the roots left of `1 − 1/W` by a grid with margins inside the strip

`RightHalfFloorCut.FarRootCover Γ J T S X U L a G` (the hypothesis of
`RightHalfFloorCut.high_cut_of_far_cover`) asks, for every root `ρ` of the principal split of the
modulus one at the stage of `L` in the rectangle enlarged by `a/G` with

    `1/2 + 1/(16T) − a/G < Re ρ < 1 − 1/W`,     `W = stripWidth 1 J (J+8)`

(the context `RightHalfFloorCut.farContext`), for a canonical point within `e/F` of `ρ` with caps
of all character tables modulo 18480, a margin `m/D` of their product, and two size conditions.
`GridCoverCut.root_cover_of_grid` constructs the same fields in `leftContext` (`Re ρ < 2`) from the
grid schemas `GridCoverSchema.gridMargin`, `gridMarginMirror` with columns up to `hi ≥ 2·Sg`.
Here the construction is repeated in `farContext`, where the columns are needed only up to

    `hi/Sg ≥ 1 − 1/W`                 (`hhi`: `W·Sg ≤ W·hi + Sg`).

The grid point selected for `ρ` is `nearest J Sg ρ`, with the column
`a = ⌊Sg·x/D⌋ + 1` (`GridCoverNearest.gridAbscissa`); from `Re ρ < 1 − 1/W` one has
`a − 1 ≤ Sg·Re ρ < Sg·(1 − 1/W)`, hence `a ≤ hi` (`abscissa_far`). In particular `hi = Sg` (the
columns up to `Re = 1`) always suffices (`strip_columns_to_one`).

Everything else is as in `GridCoverCut`: `e/F = 2/Sg`, the caps are those of
`FloorFromMarginCaps.wide_caps` with the radius `1/Dc = 1/10` (the position
`|x| ≤ anchor J − 19/40` of the grid point is `GridCoverNearest.nearest_position`, which holds
for every grid point selected for a root with `1/2 ≤ Re ρ < 2`).

## Results

* `abscissa_far`: `W·P + D < W·(D + N)` (`Re ρ < 1 − 1/W`) and `W·Sg ≤ W·hi + Sg` give
  `gridAbscissa J Sg ρ ≤ hi`.
* `nearest_margin_range`: the margin at `nearest J Sg ρ` from the two grid schemas, with the
  column range `lo ≤ a ≤ hi` as hypotheses (`GridCoverCut.nearest_margin` derives `a ≤ hi` from
  `Re ρ < 2` and `2·Sg ≤ hi`).
* `far_cover_facts`, `far_cover_of_grid` (**the `FarRootCover`**).
* `high_cut_of_strip_grid`: `highCut` at the stage of `L` from the strip grid, the stage payment
  `cost 1 J · floorBound 1 J (J+8) ≤ 2^(prescribedStage 1 J L)` of the right half and the size
  condition `4779·C·(2·D′) ≤ m·L` of the covering (`C = costCap 18480 J`,
  `D′ = D·M^(count 18480)`, `M = charCap 18480 J`).
* `high_stage_cut_of_strip_grid`: the same as `CutTransferCut.HighStageCut` for the report
  rectangle; `high_stage_cut_of_strip_grid_length`: with the payment as `cost·floorBound ≤ 2·L`.
* `strip_columns_to_one`: `W·Sg ≤ W·Sg + Sg`; `lo_of_half`: `hlo` from `2·lo ≤ Sg + 2`
  (`lo/Sg ≤ 1/2 + 1/Sg`) and `16·T·a ≤ G`.

Not proved here (explicit hypotheses): the two grid schemas at the stage
`reportSplitStage 18480 J L`; `hlo`, `hhi`, `hNj`; `40 ≤ Sg`, `room`; `1 ≤ D`; the stage payment;
the size condition on `L`; `8 ≤ L`, `1 ≤ G`, `16·T·a ≤ G`, and in the general form `1 ≤ T`,
`1 ≤ S`, `U ≤ S·(J+1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridFar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots)
open FarRightSums (ordinals)
open MarginFamilyCap (capBlocks)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open RHLevelTowerBudget (costCap cost_cap_positive)
open RHLevelTowerChain (towerLevel tower_positive)
open RHRootGuardExclusion (rectS rectX rectU rect_geometry)
open CutTransferCut (highCut HighStageCut subst_reportSplitStage)
open FloorFromMarginCaps (wide_caps)
open FloorFromMarginFactor (factor_denominator_positive)
open HighStageRootsRegion (region_coordinates)
open HighStageRootsSmall (size_of_length stage_exceeds_length)
open HighStageRootsCut (cutContext leftContext stageRoots shift_one shifted_guards shifted_length)
open GridCoverNearest (gridAbscissa nearest nearest_canonical nearest_distance nearest_upper
  nearest_lower abscissa_bounds abscissa_left up_range down_range nearest_position)
open GridCoverSchema (gridMargin gridMarginMirror subst_gridMargin subst_gridMarginMirror
  grid_margin_at grid_margin_mirror_at evaluate_point_congr)
open GridCoverCut (subst_tower subst_costCap coverPoint)
open RightHalfFloorLine (stripWidth)
open RightHalfFloorRoot (floorBound)
open RightHalfFloorShift (shift_stripWidth)
open RightHalfFloorCut (farContext FarRootCover high_cut_of_far_cover)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The column of the grid point of a point left of `1 − 1/W` -/

/-- **The rightmost column.** If `Re s < 1 − 1/W` (`W·P + D < W·(D + N)`) and
`hi/S ≥ 1 − 1/W` (`W·S ≤ W·hi + S`), then the column `⌊S·x/D⌋ + 1` of the grid point is at most
`hi`. -/
theorem abscissa_far (J S r W hi : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r))
    (far : Γ ⊢[PRAAx] lt (W*realPositive J r+rawDen r) (W*(rawDen r+realNegative r)))
    (hhi : Γ ⊢[PRAAx] le (W*S) (W*hi+S)) :
    Γ ⊢[PRAAx] le (gridAbscissa J S r) hi := by
  have ex : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r+rootAbscissa J r := eq_add_of_le order
  have e1 := natEq ex
  have far' : Γ ⊢[PRAAx] le (succ (W*realPositive J r+rawDen r))
      (W*(rawDen r+realNegative r)) := far
  have ab : Γ ⊢[PRAAx] le (rawDen r*gridAbscissa J S r) (S*rootAbscissa J r+rawDen r) :=
    (abscissa_bounds (Γ := Γ) J S r).andE₂
  have scaled : Γ ⊢[PRAAx] le (succ ((W*rawDen r)*gridAbscissa J S r))
      ((W*rawDen r)*succ hi) := by
    ipra_le 𝔞 W*sl ab + 𝔞 S*sl far' + 𝔞 (rawDen r)*sl hhi + sl hS with 𝔞 W*𝔞 S*e1
  have scaled' : Γ ⊢[PRAAx] lt ((W*rawDen r)*gridAbscissa J S r) ((W*rawDen r)*succ hi) := scaled
  exact Order.le_of_lt_succ (Order.lt_of_mul_lt_mul_left scaled')

/-- The columns up to `Re = 1` reach `1 − 1/W`. -/
theorem strip_columns_to_one (W S : PTm n) : Γ ⊢[PRAAx] le (W*S) (W*S+S) := le_add_right _ _

/-- **The leftmost column at `1/2 + 1/S`.** If `2·lo ≤ S + 2` and `16·T·a ≤ G`, then
`lo/S ≤ 1/2 + 1/(16T) − a/G + 1/S` in the cleared form of `GridCoverCut`. -/
theorem lo_of_half (T G a S lo : PTm n) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (hlo : Γ ⊢[PRAAx] le (two*lo) (S+two)) :
    Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+a*S)) ((num 8*T+one)*(G*S)+(num 16*T)*G) := by
  ipra_le 8*𝔞 T*𝔞 G*sl hlo + 𝔞 S*sl haG

/-! ### The margin at the grid point, with the column range as hypotheses -/

/-- **The margin of the product table at the grid point selected for a point**, from the grid
schemas on the two sides of the axis, for a point whose grid column is in the range of the
schemas. -/
theorem nearest_margin_range (q J κ kp ρ Sr U e G Sg lo hi Nj m D : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hSr : Γ ⊢[PRAAx] le one Sr) (hSg : Γ ⊢[PRAAx] le one Sg)
    (ha₁ : Γ ⊢[PRAAx] le lo (gridAbscissa J Sg ρ))
    (ha₂ : Γ ⊢[PRAAx] le (gridAbscissa J Sg ρ) hi)
    (up : Γ ⊢[PRAAx] le (G*(Sr*imagPositive ρ))
      (G*(U*rawDen ρ+Sr*imagNegative ρ)+Sr*(e*rawDen ρ)))
    (down : Γ ⊢[PRAAx] le (G*(Sr*imagNegative ρ))
      (G*(U*rawDen ρ+Sr*imagPositive ρ)+Sr*(e*rawDen ρ)))
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+Sr*e)) ((G*Sr)*Nj))
    (upper : Γ ⊢[PRAAx] gridMargin q J κ kp Sg lo hi Nj m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror q J κ kp Sg lo hi Nj m D) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q J κ kp) (nearest J Sg ρ)) m D := by
  have hGS : Γ ⊢[PRAAx] le one (G*Sr) := Common.one_le_mul _ _ hG hSr
  have hu := up_range Sg ρ G Sr U e Nj hGS up hNj
  have hd := down_range Sg ρ G Sr U e Nj hGS down hNj
  refine (le_total (imagNegative ρ) (imagPositive ρ)).orE ?_ ?_
  · have e₁ := nearest_upper J Sg ρ hSg.wk
      (Prf.hyp0 : (le (imagNegative ρ) (imagPositive ρ) :: Γ) ⊢[PRAAx] _)
    exact lower_congr (evaluate_point_congr e₁.eqSymm) (.eqRefl _) (.eqRefl _)
      (grid_margin_at upper.wk ha₁.wk ha₂.wk hu.wk)
  · have e₁ := nearest_lower J Sg ρ hSg.wk
      (Prf.hyp0 : (le (imagPositive ρ) (imagNegative ρ) :: Γ) ⊢[PRAAx] _)
    exact lower_congr (evaluate_point_congr e₁.eqSymm) (.eqRefl _) (.eqRefl _)
      (grid_margin_mirror_at mirror.wk ha₁.wk ha₂.wk hd.wk)

/-! ### The covering -/

section Cover

variable (J T S X U L a G κ Sg lo hi Nj m D : PTm n)

/-- **All facts of the covering by the strip grid**, in the context of a root with
`1/2 + 1/(16T) − a/G < Re ρ < 1 − 1/W`. -/
theorem far_cover_facts
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+a*Sg)) ((num 8*T+one)*(G*Sg)+(num 16*T)*G))
    (hhi : Γ ⊢[PRAAx] le (stripWidth one J (J+num 8)*Sg) (stripWidth one J (J+num 8)*hi+Sg))
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+S*a)) ((G*S)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*two)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel J κ (reportSplitStage towerLevel J L) Sg lo hi Nj
      m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel J κ (reportSplitStage towerLevel J L) Sg lo
      hi Nj m D) :
    farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx]
      (canonical (coverPoint J L Sg) ⋏ (le one (Syn.shift D) ⋏ le one (Syn.shift Sg))) ⋏
      ((distanceBounded (entry (stageRoots one J L) (var 0)) (coverPoint J L Sg) two
          (Syn.shift Sg) ⋏ le (two*(num 10*two)) (Syn.shift Sg)) ⋏
      (capBlocks charTableF (ordinals (succ (count towerLevel)))
          (charData towerLevel (Syn.shift J) (Syn.shift κ)
            (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)))
          (succ (count towerLevel)) (coverPoint J L Sg) one (num 10)
          (charCap towerLevel (Syn.shift J)) ⋏
        (lower (evaluate (characterTable towerLevel (Syn.shift J) (Syn.shift κ)
            (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L))) (coverPoint J L Sg))
          (Syn.shift m) (Syn.shift D) ⋏
        le (two*((num 8*(num 10*charCap towerLevel (Syn.shift J))*two)*
            (Syn.shift D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel))))
          (Syn.shift m*Syn.shift Sg)))) := by
  let Δ := farContext Γ one J T S X U a G (stageRoots one J L)
  let ρ : PTm (n+1) := entry (stageRoots one J L) (var 0)
  let R : PTm (n+1) := PrincipalTaylorSplit.roots one (Syn.shift J)
    (reportSplitStage one (Syn.shift J) (Syn.shift L))
  let W : PTm (n+1) := stripWidth (Syn.shift one) (Syn.shift J) (Syn.shift J+num 8)
  -- the outer hypotheses under the binder
  have g : Δ ⊢[PRAAx] _ := (shifted_guards J T S U a G hG hT hS hU haG).wk.wk.wk.wk.wk.wk.wk.wk
  have hL' : Δ ⊢[PRAAx] le (num 8) (Syn.shift L) :=
    (shifted_length L hL).wk.wk.wk.wk.wk.wk.wk.wk
  have hSg₀ : Γ.map Fm.shift ⊢[PRAAx] le (num 40) (Syn.shift Sg) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_num] using hSg.shift
  have hSg' : Δ ⊢[PRAAx] le (num 40) (Syn.shift Sg) := hSg₀.wk.wk.wk.wk.wk.wk.wk.wk
  have hSg1 : Δ ⊢[PRAAx] le one (Syn.shift Sg) :=
    le_trans (Common.one_le_succ (num 39)) hSg'
  have hD' : Δ ⊢[PRAAx] le one (Syn.shift D) := (Order.shift_one_le hD).wk.wk.wk.wk.wk.wk.wk.wk
  have hlo₀ : Γ.map Fm.shift ⊢[PRAAx] le
      ((num 16*Syn.shift T)*(Syn.shift G*Syn.shift lo+Syn.shift a*Syn.shift Sg))
      ((num 8*Syn.shift T+one)*(Syn.shift G*Syn.shift Sg)+(num 16*Syn.shift T)*Syn.shift G) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add, PTm.subst_num,
      PTm.subst_succ, PTm.subst_zero] using hlo.shift
  have e8 : (Syn.shift (J+num 8) : PTm (n+1)) = Syn.shift J+num 8 := by
    simp only [Syn.shift, PTm.subst_add, PTm.subst_num]
  have hhi₁ : Γ.map Fm.shift ⊢[PRAAx] Fm.shift
      (le (stripWidth one J (J+num 8)*Sg) (stripWidth one J (J+num 8)*hi+Sg)) := hhi.shift
  have eW : (Syn.shift (stripWidth one J (J+num 8)) : PTm (n+1)) = W := by
    rw [shift_stripWidth, e8]
  have ehhi : Fm.shift (le (stripWidth one J (J+num 8)*Sg) (stripWidth one J (J+num 8)*hi+Sg)) =
      (le (W*Syn.shift Sg) (W*Syn.shift hi+Syn.shift Sg) : Fm PTm (n+1)) := by
    rw [← eW]
    simp only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add]
  have hhi₀ : Γ.map Fm.shift ⊢[PRAAx] le (W*Syn.shift Sg) (W*Syn.shift hi+Syn.shift Sg) := by
    rw [← ehhi]; exact hhi₁
  have hNj₀ : Γ.map Fm.shift ⊢[PRAAx] le
      (Syn.shift Sg*(Syn.shift G*Syn.shift U+Syn.shift S*Syn.shift a))
      ((Syn.shift G*Syn.shift S)*Syn.shift Nj) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add] using hNj.shift
  have room₀ : Γ.map Fm.shift ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (Syn.shift J))*two)*
        (Syn.shift D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel))))
      (Syn.shift m*Syn.shift Sg) := by
    simpa [Fm.shift, Syn.shift, subst_tower] using room.shift
  have upper₀ : Γ.map Fm.shift ⊢[PRAAx] gridMargin towerLevel (Syn.shift J) (Syn.shift κ)
      (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)) (Syn.shift Sg) (Syn.shift lo)
      (Syn.shift hi) (Syn.shift Nj) (Syn.shift m) (Syn.shift D) := by
    simpa only [Fm.shift, Syn.shift, subst_gridMargin, subst_reportSplitStage, subst_tower]
      using upper.shift
  have mirror₀ : Γ.map Fm.shift ⊢[PRAAx] gridMarginMirror towerLevel (Syn.shift J) (Syn.shift κ)
      (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)) (Syn.shift Sg) (Syn.shift lo)
      (Syn.shift hi) (Syn.shift Nj) (Syn.shift m) (Syn.shift D) := by
    simpa only [Fm.shift, Syn.shift, subst_gridMarginMirror, subst_reportSplitStage, subst_tower]
      using mirror.shift
  -- the hypotheses of the context
  have far₀ : Δ ⊢[PRAAx] lt (W*realPositive (Syn.shift J) ρ+rawDen ρ)
      (W*(rawDen ρ+realNegative ρ)) := Prf.hyp0
  have left₀ : Δ ⊢[PRAAx] lt (realPositive (Syn.shift J) ρ) (two*rawDen ρ+realNegative ρ) :=
    Prf.hyp0.wk
  have cut₀ : Δ ⊢[PRAAx] lt
      ((num 8*Syn.shift T+one)*(Syn.shift G*rawDen ρ)+
        (num 16*Syn.shift T)*(Syn.shift G*realNegative ρ))
      ((num 16*Syn.shift T)*(Syn.shift G*realPositive (Syn.shift J) ρ+Syn.shift a*rawDen ρ)) :=
    Prf.hyp0.wk.wk
  have down₀ : Δ ⊢[PRAAx] le (Syn.shift G*(Syn.shift S*imagNegative ρ))
      (Syn.shift G*(Syn.shift U*rawDen ρ+Syn.shift S*imagPositive ρ)+
        Syn.shift S*(Syn.shift a*rawDen ρ)) := Prf.hyp0.wk.wk.wk
  have up₀ : Δ ⊢[PRAAx] le (Syn.shift G*(Syn.shift S*imagPositive ρ))
      (Syn.shift G*(Syn.shift U*rawDen ρ+Syn.shift S*imagNegative ρ)+
        Syn.shift S*(Syn.shift a*rawDen ρ)) := Prf.hyp0.wk.wk.wk.wk
  have right₀ : Δ ⊢[PRAAx] le (Syn.shift G*realPositive (Syn.shift J) ρ)
      (Syn.shift G*(two*rawDen ρ+realNegative ρ)+Syn.shift a*rawDen ρ) :=
    Prf.hyp0.wk.wk.wk.wk.wk
  have live₀ : Δ ⊢[PRAAx] lt (var 0) (length (stageRoots one J L)) :=
    Prf.hyp0.wk.wk.wk.wk.wk.wk.wk
  have live₁ : Δ ⊢[PRAAx] lt (var 0) (length R) := by
    simpa only [stageRoots, shift_one] using live₀
  have hc₁ : Δ ⊢[PRAAx] canonical (entry R (var 0)) :=
    canonical_coefficient_at (principalRoots one (Syn.shift J) (Syn.shift L)) (var 0)
      (principal_roots_canonical one (Syn.shift J) (Syn.shift L) (le_refl one) hL') live₁
  have hc : Δ ⊢[PRAAx] canonical ρ := by
    simpa only [ρ, stageRoots, shift_one] using hc₁
  -- the coordinates of the root
  have rc := region_coordinates (Γ := Δ) (Syn.shift J) ρ (Syn.shift T) (Syn.shift S)
    (Syn.shift U) (Syn.shift a) (Syn.shift G) g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁
    g.andE₂.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂ right₀ up₀ down₀ cut₀
  have half := rc.andE₁
  have order : Δ ⊢[PRAAx] le (realNegative ρ) (realPositive (Syn.shift J) ρ) := by
    ipra_le! with [half]
  -- the column range
  have ha₁ : Δ ⊢[PRAAx] le (Syn.shift lo) (gridAbscissa (Syn.shift J) (Syn.shift Sg) ρ) :=
    abscissa_left (Syn.shift J) (Syn.shift Sg) ρ (Syn.shift T) (Syn.shift G) (Syn.shift a)
      (Syn.shift lo) hSg1 g.andE₂.andE₁ g.andE₁ order cut₀ hlo₀.wk.wk.wk.wk.wk.wk.wk.wk
  have ha₂ : Δ ⊢[PRAAx] le (gridAbscissa (Syn.shift J) (Syn.shift Sg) ρ) (Syn.shift hi) :=
    abscissa_far (Syn.shift J) (Syn.shift Sg) ρ W (Syn.shift hi) hSg1 order far₀
      hhi₀.wk.wk.wk.wk.wk.wk.wk.wk
  -- the facts
  have fx : Δ ⊢[PRAAx] canonical (coverPoint J L Sg) := nearest_canonical _ _ _ hSg1
  have fcover : Δ ⊢[PRAAx] distanceBounded ρ (coverPoint J L Sg) two (Syn.shift Sg) :=
    nearest_distance (Syn.shift J) (Syn.shift Sg) ρ hc hSg1 order
  have fstep : Δ ⊢[PRAAx] le (two*(num 10*two)) (Syn.shift Sg) := by ipra_le sl hSg'
  have fcaps := wide_caps towerLevel (Syn.shift J) (Syn.shift κ)
    (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)) (coverPoint J L Sg)
    (Common.pos_of_one_le tower_positive)
    (nearest_position (Γ := Δ) (Syn.shift J) (Syn.shift Sg) ρ hSg1 half left₀
      rc.andE₂.andE₂.andE₁ rc.andE₂.andE₂.andE₂)
  have fmargin := nearest_margin_range (Γ := Δ) towerLevel (Syn.shift J) (Syn.shift κ)
    (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)) ρ (Syn.shift S)
    (Syn.shift U) (Syn.shift a) (Syn.shift G) (Syn.shift Sg) (Syn.shift lo) (Syn.shift hi)
    (Syn.shift Nj) (Syn.shift m) (Syn.shift D) g.andE₁ g.andE₂.andE₂.andE₁ hSg1 ha₁ ha₂ up₀ down₀
    hNj₀.wk.wk.wk.wk.wk.wk.wk.wk upper₀.wk.wk.wk.wk.wk.wk.wk.wk mirror₀.wk.wk.wk.wk.wk.wk.wk.wk
  exact .andI (.andI fx (.andI hD' hSg1))
    (.andI (.andI fcover fstep) (.andI fcaps (.andI fmargin room₀.wk.wk.wk.wk.wk.wk.wk.wk)))

/-- **The covering of the roots left of `1 − 1/W` by the strip grid with margins.** The selected
point is the grid point `nearest J Sg ρ`, the distance is `2/Sg`, the radius of the caps is
`1/10`. -/
def far_cover_of_grid
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+a*Sg)) ((num 8*T+one)*(G*Sg)+(num 16*T)*G))
    (hhi : Γ ⊢[PRAAx] le (stripWidth one J (J+num 8)*Sg) (stripWidth one J (J+num 8)*hi+Sg))
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+S*a)) ((G*S)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*two)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel J κ (reportSplitStage towerLevel J L) Sg lo hi Nj
      m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel J κ (reportSplitStage towerLevel J L) Sg lo
      hi Nj m D) :
    FarRootCover Γ J T S X U L a G :=
  have fs := far_cover_facts (Γ := Γ) J T S X U L a G κ Sg lo hi Nj m D hL hG hT hS hU haG hSg hD
    hlo hhi hNj room upper mirror
  { x := coverPoint J L Sg
    κ := Syn.shift κ
    Dc := num 10
    m := Syn.shift m
    D := Syn.shift D
    e := two
    F := Syn.shift Sg
    point_canonical := fs.andE₁.andE₁
    radius_positive := Common.one_le_succ (num 9)
    margin_positive := fs.andE₁.andE₂.andE₁
    step_positive := Common.one_le_two
    distance_positive := fs.andE₁.andE₂.andE₂
    cover := fs.andE₂.andE₁.andE₁
    step := fs.andE₂.andE₁.andE₂
    caps := fs.andE₂.andE₂.andE₁
    margin := fs.andE₂.andE₂.andE₂.andE₁
    room := fs.andE₂.andE₂.andE₂.andE₂ }

/-- **The cut of the roots of the stage of `L` from the strip grid with margins**, under the
stage payment of the right half and `4779·C·(2·D′) ≤ m·L`. -/
theorem high_cut_of_strip_grid
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+a*Sg)) ((num 8*T+one)*(G*Sg)+(num 16*T)*G))
    (hhi : Γ ⊢[PRAAx] le (stripWidth one J (J+num 8)*Sg) (stripWidth one J (J+num 8)*hi+Sg))
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+S*a)) ((G*S)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*two)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel J κ (reportSplitStage towerLevel J L) Sg lo hi Nj
      m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel J κ (reportSplitStage towerLevel J L) Sg lo
      hi Nj m D)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one J*floorBound one J (J+num 8))
      (unit (prescribedStage one J L)))
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel J)*(two*(D * pw (charCap towerLevel J) (count towerLevel))))
      (m*L)) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))
      a G := by
  have size₀ : Γ.map Fm.shift ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (Syn.shift J))*
        (two*(Syn.shift D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel))))
      (Syn.shift m*Syn.shift L) := by
    simpa [Fm.shift, Syn.shift, subst_tower, subst_costCap] using size.shift
  have hD' : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one (Syn.shift D) :=
    (Order.shift_one_le hD).wk.wk.wk.wk.wk.wk.wk.wk
  exact high_cut_of_far_cover J L T S X U a G hL hG hT hS hU haG pay
    (far_cover_of_grid J T S X U L a G κ Sg lo hi Nj m D hL hG hT hS hU haG hSg hD hlo hhi hNj
      room upper mirror)
    (size_of_length (Syn.shift J) (Syn.shift L) _ (Syn.shift m)
      (Common.one_le_mul _ _
        (Common.one_le_mul _ _ (Common.one_le_succ (num 4778))
          (cost_cap_positive towerLevel (Syn.shift J) tower_positive))
        (Common.one_le_mul _ _ Common.one_le_two
          (factor_denominator_positive towerLevel (Syn.shift J) (Syn.shift D) hD')))
      size₀.wk.wk.wk.wk.wk.wk.wk.wk)

end Cover

/-! ### The report rectangle -/

section Report

variable (n₀ y : PTm n)

/-- **`HighStageCut` at the modulus one from the strip grid with margins at the level 18480.**
The high stage is `reportSplitStage 1 J L`, `J = reportJT 1 y`. -/
theorem high_stage_cut_of_strip_grid (L a G κ Sg lo hi Nj m D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*(G*lo+a*Sg))
      ((num 8*reportLT n₀+one)*(G*Sg)+(num 16*reportLT n₀)*G))
    (hhi : Γ ⊢[PRAAx] le (stripWidth one (reportJT one y) (reportJT one y+num 8)*Sg)
      (stripWidth one (reportJT one y) (reportJT one y+num 8)*hi+Sg))
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*rectU n₀ y one+rectS n₀ y one*a)) ((G*rectS n₀ y one)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one y))*two)*
        (D * pw (charCap towerLevel (reportJT one y)) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi Nj m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi Nj m D)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one (reportJT one y)*
        floorBound one (reportJT one y) (reportJT one y+num 8))
      (unit (prescribedStage one (reportJT one y) L)))
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (reportJT one y))*
        (two*(D * pw (charCap towerLevel (reportJT one y)) (count towerLevel))))
      (m*L)) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) L) a G :=
  have geometry := rect_geometry n₀ y one hn₀ (le_refl one)
  high_cut_of_strip_grid (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
    (rectU n₀ y one) L a G κ Sg lo hi Nj m D hL hG
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG hSg hD hlo hhi hNj room upper mirror pay size

/-- **The same with the stage payment as a lower bound on the length term**:
`cost 1 J · floorBound 1 J (J+8) ≤ 2·L`. -/
theorem high_stage_cut_of_strip_grid_length (L a G κ Sg lo hi Nj m D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*(G*lo+a*Sg))
      ((num 8*reportLT n₀+one)*(G*Sg)+(num 16*reportLT n₀)*G))
    (hhi : Γ ⊢[PRAAx] le (stripWidth one (reportJT one y) (reportJT one y+num 8)*Sg)
      (stripWidth one (reportJT one y) (reportJT one y+num 8)*hi+Sg))
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*rectU n₀ y one+rectS n₀ y one*a)) ((G*rectS n₀ y one)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one y))*two)*
        (D * pw (charCap towerLevel (reportJT one y)) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi Nj m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi Nj m D)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one (reportJT one y)*
        floorBound one (reportJT one y) (reportJT one y+num 8)) (two*L))
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (reportJT one y))*
        (two*(D * pw (charCap towerLevel (reportJT one y)) (count towerLevel))))
      (m*L)) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) L) a G :=
  high_stage_cut_of_strip_grid n₀ y L a G κ Sg lo hi Nj m D hn₀ hL hG haG hSg hD hlo hhi hNj room
    upper mirror (le_trans pay (stage_exceeds_length (reportJT one y) L)) size

end Report

#print axioms abscissa_far
#print axioms lo_of_half
#print axioms nearest_margin_range
#print axioms far_cover_facts
#print axioms far_cover_of_grid
#print axioms high_cut_of_strip_grid
#print axioms high_stage_cut_of_strip_grid
#print axioms high_stage_cut_of_strip_grid_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StripGridFar
