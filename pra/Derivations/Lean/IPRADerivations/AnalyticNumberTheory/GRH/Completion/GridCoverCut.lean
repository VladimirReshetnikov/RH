import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverNearest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverSchema

/-!
# The covering of the roots of a free high stage by a grid with margins

`HighStageRootsCut.RootCover Γ J T S X U L a G` (the hypothesis of `high_cut_of_cover`) asks, for
every root `ρ` of the principal split of the modulus one at the stage of `L` in the rectangle
enlarged by `a/G` with `1/2 + 1/(16T) − a/G < Re ρ < 2` (the context `leftContext`), for a
canonical point `x` within `e/F` of `ρ` with caps of all character tables modulo 18480 about `x`,
a margin `m/D` of their product at `x`, and two size conditions. Here it is CONSTRUCTED from the
margin schema of `GridCoverSchema` over a grid of the denominator `Sg` (an arbitrary term of the
outer context; `S` is the denominator of the rectangle, a different term):

    `x = nearest J Sg ρ`,   `e/F = 2/Sg`,   `Dc = 10`,   `m`, `D` the constants of the schema.

The grid hypotheses: columns `lo ≤ i ≤ hi`, rows `j ≤ Nj`, on both sides of the axis,

    `gridMargin towerLevel J κ kp Sg lo hi Nj m D`,   `gridMarginMirror …`   (`kp = reportSplitStage towerLevel J L`),
    `lo/Sg ≤ 1/2 + 1/(16T) − a/G + 1/Sg`      (`hlo`: the leftmost column is within one step of the cut),
    `2·Sg ≤ hi`                               (`hhi`: the columns reach `Re = 2`),
    `Nj/Sg ≥ U/S + a/G`                       (`hNj`: the rows reach the height of the enlarged rectangle).

## Results

* `nearest_margin`: in any context, for a point `ρ` of the region, the margin of the product table
  at `nearest J Sg ρ` from the two grid schemas (the sign of the ordinate is decided inside:
  `le_total`, `nearest_upper` / `nearest_lower`).
* `cover_facts`: all facts of the covering in `leftContext`.
* `root_cover_of_grid`: **the `RootCover`**. Its size conditions are hypotheses on `Sg`:

      `40 ≤ Sg`                                         (`step`: `2·Dc·e ≤ F`),
      `320·M^(count+1)·D ≤ m·Sg`                        (`room`: `2·(8·Dc·M·e)·D′ ≤ m·F`,
                                                         `M = charCap 18480 J`, `D′ = D·M^count`),

  the second written as `2·((8·(10·M)·2)·(D·M^count)) ≤ m·Sg`. The caps are derived
  (`FloorFromMarginCaps.wide_caps`; the position `|x| ≤ anchor J − 19/40` of the grid point is
  `GridCoverNearest.nearest_position`).
* `high_cut_of_grid`, `high_stage_cut_of_grid`: `highCut` and `CutTransferCut.HighStageCut` at the
  stage of `L` from the grid schemas and `4779·C·(2·D′) ≤ m·L`
  (`high_cut_of_cover_length`).
* `high_stage_cut_of_grid_last` (**the stage chosen last**): with rows up to `(J+2)·Sg` and
  `4779·C·(2·D′) ≤ m·N₀`: `HighStageCut` at the stage of `L = N₀ + 8` from the grid schemas at the
  stage of that `L`.
* `room_of_choice` (**the order of choices**): the grid of the cover can BE the mesh of the margins
  of `VerticalSegmentCut.real_vertical_margin`. If `Sg = 2·t·(Gn+1)` and
  `512·U·(M^(count+1)·(D₀·2·4^(Gr+1))·4^(U(Gn+1))) ≤ t` (the mesh choice `eS`, `ht` of that
  theorem), `1 ≤ a`, `1 ≤ U`, then `room` holds for the margin
  `a/(D₀·2·4^(Gr+1)·2·4^(U(Gn+1)))` of that theorem, and `40 ≤ Sg`. No further inequality between
  `t` and the margin is needed: `room` needs `640·W ≤ a·Sg` and the mesh choice gives
  `1024·U·(Gn+1)·W ≤ Sg`, `W = M^(count+1)·D₀·2·4^(Gr+1)·4^(U(Gn+1))`.

## The order of choices

1. `J`, `T`, the rectangle and the cut margin `a/G` are given (`a/G ≤ 1/(16T)`).
2. The constants of the margins: start margin `a₀/D₀`, the bounds `Gr`, `Gn`, the height `U`.
   They determine the margin `m/D` (independent of the mesh).
3. The mesh denominator `Sg` is bounded BELOW by the margin (`room`) and by the propagation of the
   margin (`ht`); the second implies the first (`room_of_choice`). Nothing bounds `Sg` from above
   here, but every column `lo..hi` of the grid of the cover must be a foot of a vertical mesh, so
   the real mesh must have the same denominator (`m = 1` in `real_vertical_margin`: `S = S₀`,
   hence `t₀·(Gr+1) = t·(Gn+1)` and both lower bounds on `t₀`, `t`).
4. The length `L` (the stage) last: `4779·C·(2·D′) ≤ m·L`. The grid schemas are needed at the
   stage `kp = reportSplitStage 18480 J L` of THAT `L` with the constants `m`, `D`, `Sg` fixed in
   steps 2 and 3. This uniformity of the margin in the stage is not derived here; it is the content
   of the hypotheses `upper`, `mirror` of `high_stage_cut_of_grid_last`.

Not proved here (explicit hypotheses): the two grid schemas (`GridCoverVertical` reduces their
columns to `real_vertical_margin` and to its mirror version); `hlo`, `hhi`, `hNj` (`GridCoverNearest.report_height`
gives `hNj` for `Nj = (J+2)·Sg`); `40 ≤ Sg`, `room`; the size condition on `L`; `1 ≤ D`;
`16·T·a ≤ G`, `1 ≤ G`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots)
open FarRightSums (ordinals)
open MarginFamilyCap (capBlocks)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open RHLevelTowerBudget (costCap)
open RHLevelTowerChain (towerLevel tower_positive)
open RHRootGuardExclusion (rectS rectX rectU rect_geometry)
open CutTransferCut (highCut HighStageCut subst_reportSplitStage)
open FloorFromMarginCaps (wide_caps)
open HighStageRootsRegion (region_coordinates)
open HighStageRootsCut (leftContext stageRoots shift_one shifted_guards shifted_length
  RootCover high_cut_of_cover_length)
open GridCoverNearest (nearest nearest_canonical nearest_distance nearest_upper nearest_lower
  abscissa_right abscissa_left up_range down_range nearest_position report_height)
open GridCoverSchema (gridMargin gridMarginMirror subst_gridMargin subst_gridMarginMirror
  grid_margin_at grid_margin_mirror_at evaluate_point_congr)
open scoped Fm

variable {n : ℕ}

ipra_subst costCap [PrincipalCanonicalCostBound.commonBase, RetainedAxisReportPrecision.size]

/-- The level 18480 is a closed term. -/
theorem subst_tower {k : ℕ} (σ : Fin n → PTm k) :
    Syn.subst σ (towerLevel : PTm n) = towerLevel := by
  simp only [towerLevel, RHLevelTowerChain.level2310, RHLevelTowerChain.level210,
    RHLevelTowerChain.level30, RHLevelTowerChain.level6, RHLevelTowerChain.level2, PTm.subst_mul,
    PTm.subst_num, PTm.subst_succ, PTm.subst_zero, one, two]

variable {Γ : List (Fm PTm n)}

/-! ### The margin at the grid point of a point of the region -/

/-- **The margin of the product table at the grid point selected for a point of the region**, from
the grid schemas on the two sides of the axis. -/
theorem nearest_margin (q J κ kp ρ T Sr U e G Sg lo hi Nj m D : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hSr : Γ ⊢[PRAAx] le one Sr)
    (hSg : Γ ⊢[PRAAx] le one Sg)
    (order : Γ ⊢[PRAAx] le (realNegative ρ) (realPositive J ρ))
    (left : Γ ⊢[PRAAx] lt (realPositive J ρ) (two*rawDen ρ+realNegative ρ))
    (up : Γ ⊢[PRAAx] le (G*(Sr*imagPositive ρ))
      (G*(U*rawDen ρ+Sr*imagNegative ρ)+Sr*(e*rawDen ρ)))
    (down : Γ ⊢[PRAAx] le (G*(Sr*imagNegative ρ))
      (G*(U*rawDen ρ+Sr*imagPositive ρ)+Sr*(e*rawDen ρ)))
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*rawDen ρ)+(num 16*T)*(G*realNegative ρ))
      ((num 16*T)*(G*realPositive J ρ+e*rawDen ρ)))
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+e*Sg)) ((num 8*T+one)*(G*Sg)+(num 16*T)*G))
    (hhi : Γ ⊢[PRAAx] le (two*Sg) hi)
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+Sr*e)) ((G*Sr)*Nj))
    (upper : Γ ⊢[PRAAx] gridMargin q J κ kp Sg lo hi Nj m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror q J κ kp Sg lo hi Nj m D) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q J κ kp) (nearest J Sg ρ)) m D := by
  have ha₁ := abscissa_left J Sg ρ T G e lo hSg hT hG order cut hlo
  have ha₂ := le_trans (abscissa_right J Sg ρ hSg order left) hhi
  refine (le_total (imagNegative ρ) (imagPositive ρ)).orE ?_ ?_
  · exact lower_congr (evaluate_point_congr (nearest_upper J Sg ρ hSg.wk Prf.hyp0).eqSymm)
      (.eqRefl _) (.eqRefl _)
      (grid_margin_at upper.wk ha₁.wk ha₂.wk (up_range Sg ρ G Sr U e Nj (by ipra_pos [hG, hSr]) up hNj).wk)
  · exact lower_congr (evaluate_point_congr (nearest_lower J Sg ρ hSg.wk Prf.hyp0).eqSymm)
      (.eqRefl _) (.eqRefl _)
      (grid_margin_mirror_at mirror.wk ha₁.wk ha₂.wk (down_range Sg ρ G Sr U e Nj (by ipra_pos [hG, hSr]) down hNj).wk)

/-! ### The covering -/

/-- The grid point selected for the entry `var 0` of the root list of the stage of `L`. -/
abbrev coverPoint (J L Sg : PTm n) : PTm (n+1) :=
  nearest (Syn.shift J) (Syn.shift Sg) (entry (stageRoots one J L) (var 0))

section Cover

variable (J T S X U L a G κ Sg lo hi Nj m D : PTm n)

/-- **All facts of the covering by the grid**, in the context of a root of the region. -/
theorem cover_facts
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+a*Sg)) ((num 8*T+one)*(G*Sg)+(num 16*T)*G))
    (hhi : Γ ⊢[PRAAx] le (two*Sg) hi)
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+S*a)) ((G*S)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*two)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel J κ (reportSplitStage towerLevel J L) Sg lo hi Nj
      m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel J κ (reportSplitStage towerLevel J L) Sg lo
      hi Nj m D) :
    leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx]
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
  let Δ := leftContext Γ J T S X U a G (stageRoots one J L)
  let ρ : PTm (n+1) := entry (stageRoots one J L) (var 0)
  let R : PTm (n+1) := PrincipalTaylorSplit.roots one (Syn.shift J)
    (reportSplitStage one (Syn.shift J) (Syn.shift L))
  let wk7 : ∀ {φ}, (Γ.map Fm.shift ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ) := fun h => h.wk.wk.wk.wk.wk.wk.wk
  -- the outer hypotheses under the binder
  have g : Δ ⊢[PRAAx] _ := wk7 (shifted_guards J T S U a G hG hT hS hU haG)
  have hSg' : Δ ⊢[PRAAx] le (num 40) (Syn.shift Sg) := wk7 (by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_num] using hSg.shift)
  have hSg1 : Δ ⊢[PRAAx] le one (Syn.shift Sg) := le_trans (Common.one_le_succ (num 39)) hSg'
  have eR : R = stageRoots one J L := by simp only [R, stageRoots, shift_one]
  -- the hypotheses of the context
  have hc : Δ ⊢[PRAAx] canonical ρ := by
    have h : Δ ⊢[PRAAx] canonical (entry R (var 0)) :=
      canonical_coefficient_at (principalRoots one (Syn.shift J) (Syn.shift L)) (var 0)
        (principal_roots_canonical one (Syn.shift J) (Syn.shift L) (le_refl one) (wk7 (shifted_length L hL)))
        (by simpa only [eR] using (Prf.hyp0.wk.wk.wk.wk.wk.wk : Δ ⊢[PRAAx] lt (var 0) (length (stageRoots one J L))) :
          Δ ⊢[PRAAx] lt (var 0) (length R))
    simpa only [ρ, eR] using h
  -- the coordinates of the root
  have rc := region_coordinates (Γ := Δ) (Syn.shift J) ρ (Syn.shift T) (Syn.shift S)
    (Syn.shift U) (Syn.shift a) (Syn.shift G) g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁
    g.andE₂.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂ Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk
    Prf.hyp0.wk.wk Prf.hyp0.wk
  have order : Δ ⊢[PRAAx] le (realNegative ρ) (realPositive (Syn.shift J) ρ) := by ipra_le! with [rc.andE₁]
  -- the facts
  exact .andI (.andI (nearest_canonical _ _ _ hSg1) (.andI (wk7 (Order.shift_one_le hD)) hSg1))
    (.andI (.andI (nearest_distance (Syn.shift J) (Syn.shift Sg) ρ hc hSg1 order) (by ipra_le sl hSg'))
      (.andI (wide_caps towerLevel (Syn.shift J) (Syn.shift κ)
          (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)) (coverPoint J L Sg)
          (Common.pos_of_one_le tower_positive)
          (nearest_position (Γ := Δ) (Syn.shift J) (Syn.shift Sg) ρ hSg1 rc.andE₁ Prf.hyp0
            rc.andE₂.andE₂.andE₁ rc.andE₂.andE₂.andE₂))
        (.andI (nearest_margin (Γ := Δ) towerLevel (Syn.shift J) (Syn.shift κ)
            (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)) ρ (Syn.shift T) (Syn.shift S)
            (Syn.shift U) (Syn.shift a) (Syn.shift G) (Syn.shift Sg) (Syn.shift lo) (Syn.shift hi)
            (Syn.shift Nj) (Syn.shift m) (Syn.shift D) g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁ hSg1
            order Prf.hyp0 Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk
            (wk7 (by simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add, PTm.subst_num, PTm.subst_succ, PTm.subst_zero] using hlo.shift))
            (wk7 (by simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero] using hhi.shift))
            (wk7 (by simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add] using hNj.shift))
            (wk7 (by simpa only [Fm.shift, Syn.shift, subst_gridMargin, subst_reportSplitStage, subst_tower] using upper.shift))
            (wk7 (by simpa only [Fm.shift, Syn.shift, subst_gridMarginMirror, subst_reportSplitStage, subst_tower] using mirror.shift)))
          (wk7 (by simpa [Fm.shift, Syn.shift, subst_tower] using room.shift)))))

/-- **The covering of the roots of the region by the grid with margins.** The selected point is
the grid point `nearest J Sg ρ`, the distance is `2/Sg`, the radius of the caps is `1/10`. -/
def root_cover_of_grid
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+a*Sg)) ((num 8*T+one)*(G*Sg)+(num 16*T)*G))
    (hhi : Γ ⊢[PRAAx] le (two*Sg) hi)
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+S*a)) ((G*S)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*two)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel J κ (reportSplitStage towerLevel J L) Sg lo hi Nj
      m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel J κ (reportSplitStage towerLevel J L) Sg lo
      hi Nj m D) :
    RootCover Γ J T S X U L a G :=
  have fs := cover_facts (Γ := Γ) J T S X U L a G κ Sg lo hi Nj m D hL hG hT hS hU haG hSg hD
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

/-- **The cut of the roots of the stage of `L` from the grid with margins**, under
`4779·C·(2·D′) ≤ m·L`. -/
theorem high_cut_of_grid
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+a*Sg)) ((num 8*T+one)*(G*Sg)+(num 16*T)*G))
    (hhi : Γ ⊢[PRAAx] le (two*Sg) hi)
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*U+S*a)) ((G*S)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel J)*two)*
        (D * pw (charCap towerLevel J) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel J κ (reportSplitStage towerLevel J L) Sg lo hi Nj
      m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel J κ (reportSplitStage towerLevel J L) Sg lo
      hi Nj m D)
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel J)*(two*(D * pw (charCap towerLevel J) (count towerLevel))))
      (m*L)) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))
      a G := by
  exact high_cut_of_cover_length J L T S X U a G hL hG hT hS hU haG
    (root_cover_of_grid J T S X U L a G κ Sg lo hi Nj m D hL hG hT hS hU haG hSg hD hlo hhi hNj
      room upper mirror)
    (by
      dsimp only [root_cover_of_grid]
      exact (fun {φ} (h : Γ.map Fm.shift ⊢[PRAAx] φ) => h.wk.wk.wk.wk.wk.wk.wk)
        (by simpa [Fm.shift, Syn.shift, subst_tower, subst_costCap] using size.shift))

end Cover

/-! ### The report rectangle -/

section Report

variable (n₀ y : PTm n)

/-- **`HighStageCut` at the modulus one from the grid with margins at the level 18480.** The high
stage is `reportSplitStage 1 J L`, `J = reportJT 1 y`. -/
theorem high_stage_cut_of_grid (L a G κ Sg lo hi Nj m D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*(G*lo+a*Sg))
      ((num 8*reportLT n₀+one)*(G*Sg)+(num 16*reportLT n₀)*G))
    (hhi : Γ ⊢[PRAAx] le (two*Sg) hi)
    (hNj : Γ ⊢[PRAAx] le (Sg*(G*rectU n₀ y one+rectS n₀ y one*a)) ((G*rectS n₀ y one)*Nj))
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one y))*two)*
        (D * pw (charCap towerLevel (reportJT one y)) (count towerLevel)))) (m*Sg))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi Nj m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) L) Sg lo hi Nj m D)
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (reportJT one y))*
        (two*(D * pw (charCap towerLevel (reportJT one y)) (count towerLevel))))
      (m*L)) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) L) a G :=
  have geometry := rect_geometry n₀ y one hn₀ (le_refl one)
  high_cut_of_grid (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
    (rectU n₀ y one) L a G κ Sg lo hi Nj m D hL hG
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG hSg hD hlo hhi hNj room upper mirror size

/-- **`HighStageCut` at a stage chosen last**, with the rows of the grid up to `(J+2)·Sg`: if
`4779·C·(2·D′) ≤ m·N₀`, then the grid schemas at the stage of `L = N₀ + 8` give the cut of the
roots of the stage of that `L`. -/
theorem high_stage_cut_of_grid_last (a G κ Sg lo hi m D N₀ : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (hSg : Γ ⊢[PRAAx] le (num 40) Sg) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*(G*lo+a*Sg))
      ((num 8*reportLT n₀+one)*(G*Sg)+(num 16*reportLT n₀)*G))
    (hhi : Γ ⊢[PRAAx] le (two*Sg) hi)
    (room : Γ ⊢[PRAAx] le
      (two*((num 8*(num 10*charCap towerLevel (reportJT one y))*two)*
        (D * pw (charCap towerLevel (reportJT one y)) (count towerLevel)))) (m*Sg))
    (size : Γ ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (reportJT one y))*
        (two*(D * pw (charCap towerLevel (reportJT one y)) (count towerLevel))))
      (m*N₀))
    (upper : Γ ⊢[PRAAx] gridMargin towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) (N₀+num 8)) Sg lo hi
      ((reportJT one y+two)*Sg) m D)
    (mirror : Γ ⊢[PRAAx] gridMarginMirror towerLevel (reportJT one y) κ
      (reportSplitStage towerLevel (reportJT one y) (N₀+num 8)) Sg lo hi
      ((reportJT one y+two)*Sg) m D) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) (N₀+num 8)) a G := by
  have geometry := rect_geometry (Γ := Γ) n₀ y one hn₀ (le_refl one)
  exact high_stage_cut_of_grid n₀ y (N₀+num 8) a G κ Sg lo hi ((reportJT one y+two)*Sg) m D hn₀
    (le_add_left (num 8) N₀) hG haG hSg hD hlo hhi
    (report_height Sg (reportJT one y) G (rectS n₀ y one) (rectU n₀ y one) a geometry.andE₂.andE₂
      (by ipra_le sl haG + 16 * 𝔞 a * sl (report_length_paid (Γ := Γ) n₀ hn₀) + 127 * 𝔞 a))
    room upper mirror (le_trans size (mul_le_mul_left m (le_add_right N₀ (num 8))))

end Report

/-! ### The order of choices -/

/-- **The mesh of the margins is fine enough to be the grid of the cover.** With the mesh choice
of `VerticalSegmentCut.real_vertical_margin` (`S = 2·t·(Gn+1)`,
`512·U·(M^(c+1)·(D₀·2·4^(Gr+1))·4^(U(Gn+1))) ≤ t`) and its margin
`a/(D₀·2·4^(Gr+1)·2·4^(U(Gn+1)))`, the two size conditions of the covering hold:
`2·((8·(10·M)·2)·(D·M^c)) ≤ a·S` and `40 ≤ S`. -/
theorem room_of_choice (M c D0 Gr Gn a S t U : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hD0 : Γ ⊢[PRAAx] le one D0)
    (ha : Γ ⊢[PRAAx] le one a) (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ Gn))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw M (succ c)*(D0*(two*pw two (two*succ Gr)))*
        pw two (two*(U*succ Gn))))) t) :
    Γ ⊢[PRAAx] le
        (two*((num 8*(num 10*M)*two)*
          ((D0*(two*pw two (two*succ Gr))*(two*pw two (two*(U*succ Gn))))*pw M c)))
        (a*S) ⋏
      le (num 40) S := by
  have hW : Γ ⊢[PRAAx] le one
      (U*(pw M (succ c)*(D0*(two*pw two (two*succ Gr)))*pw two (two*(U*succ Gn)))) := by
    ipra_pos [hU, hD0, pw_one_le hM (succ c)]
  refine .andI ?_ ?_
  · ipra_le 2*𝔞 t*(𝔞 Gn*𝔞 a+sl ha)+2*sl ht+
        (1024*sl hU+384)*(𝔞 (pw M (succ c))*(𝔞 D0*(2*𝔞 (pw two (two*succ Gr))))*
          𝔞 (pw two (two*(U*succ Gn)))) using
      (rw [natEq eS, natEq (pw_succ (Γ := Γ) M c)]; ipra_simps; ring)
  · ipra_le 2*𝔞 t*𝔞 Gn+2*sl ht+1024*sl hW+984 using (rw [natEq eS]; ipra_simps; ring)

#print axioms nearest_margin
#print axioms cover_facts
#print axioms root_cover_of_grid
#print axioms high_cut_of_grid
#print axioms high_stage_cut_of_grid
#print axioms high_stage_cut_of_grid_last
#print axioms room_of_choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverCut
