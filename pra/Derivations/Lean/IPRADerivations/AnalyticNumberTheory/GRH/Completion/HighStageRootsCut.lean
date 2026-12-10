import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCut

/-!
# The cut of the roots of a free high stage from a covering mesh with margins at the level 18480

`CutTransferCut.highCut J T S X U R′ a G` says: every entry `ρ` of the list `R′` with
`X/S − a/G ≤ Re ρ ≤ 2 + a/G` and `|Im ρ| ≤ U/S + a/G` has `Re ρ ≤ 1/2 + 1/(16T) − a/G`
(`CutTransferCut.HighStageCut Γ n₀ y q k′ a G` is this formula for the report rectangle and
`R′ = PrincipalTaylorSplit.roots q (reportJT q y) k′`). This module derives it for the stages

    `k′ = reportSplitStage q J L′`,     `L′ ≥ 8` an ARBITRARY length term,

(not for an arbitrary term `k′`: the level change and the right strip are stated at the prescribed
stages of a length term; `L′` is free and `2·L′ ≤ 2^(k′+1)`).

Contexts over the binder of the entry (`ρ = entry R (var 0)`, `R` the shifted list):

* `cutContext Γ J T S X U a G R`: the entry is listed, the four inequalities of the enlarged
  rectangle hold, and `Re ρ > 1/2 + 1/(16T) − a/G` (the negation of the conclusion);
* `leftContext Γ J T S X U a G R`: moreover `Re ρ < 2`.

## Results

* `high_cut_of_absurd`: `Γ ⊢ highCut J T S X U R′ a G` from `cutContext … (shift R′) ⊢ ⊥`
  (arbitrary list).
* `high_cut_of_left` (**the strip `Re ≥ 2` is free**): for `R′ = roots q J (reportSplitStage q J L)`,
  `q ≥ 1`, `L ≥ 8`, under `1 ≤ G`, `1 ≤ T`, `1 ≤ S`, `U ≤ S·(J+1)`, `16·T·a ≤ G`: the cut follows
  from `leftContext … ⊢ ⊥`. A root with `Re ρ ≥ 2` is excluded by
  `HighStageRootsRight.right_root_absurd` (`2 ≤ Re ≤ 3`, `|Im| ≤ J + 8` there).
* `RootCover Γ J T S X U L a G` (the hypothesis schema): in `leftContext` at the modulus one, a
  canonical point `x` with `|ρ − x| ≤ e/F`, `2·Dc·e ≤ F`, the caps of all tables modulo 18480
  about `x`, the margin `|P(x)| ≥ m/D` of the product table at the stages of `L`, and the mesh
  condition `2·(8·Dc·M·e)·D′ ≤ m·F` (`M = charCap 18480 J`, `D′ = D·M^(count 18480)`).
* `high_cut_of_cover`: the cut from a `RootCover` and `4779·C·(2·D′) < m·2^(k_1)`,
  `k_1 = prescribedStage 1 J L`, `C = costCap 18480 J`.
* `high_cut_of_cover_length`: the same from `4779·C·(2·D′) ≤ m·L`.
* `high_cut_of_uniform_cover` (**the stage chosen last**): if a `RootCover` is given for EVERY
  length term `L ≥ 8` and its constants satisfy `4779·C·(2·D′) ≤ m·N₀` for one term `N₀`, then the
  cut holds at `L = N₀ + 8`.
* `high_stage_cut_of_left`, `high_stage_cut_of_cover`, `high_stage_cut_of_cover_length`,
  `high_stage_cut_of_uniform_cover`: the same as `CutTransferCut.HighStageCut` for the report
  rectangle (`1 ≤ T`, `1 ≤ S`, `U ≤ S·(J+1)` from `RHRootGuardExclusion.rect_geometry`).

The three bounds on the root that the level change needs (`|ρ| ≤ A − 1/4`, `Re s ≥ 1/2`,
`|s| ≤ A`) are derived from the context (`HighStageRootsRegion.enlarged_point_bounds`), and the
root is canonical because it is listed.

Not proved here (the fields of `RootCover` and the size condition; all explicit):

* the covering (`cover`: every root of the region `1/2 + 1/(16T) − a/G < Re < 2` is within `e/F`
  of a point with a margin), the margin of the product table at that point (`margin`), the caps
  (`caps`; `FloorFromMarginCaps.wide_caps` gives them from `|x| ≤ A − 19/40`, `Dc = 10`), `room`;
* the size condition. It is a lower bound on `L` only if the margin `m/D` supplied at the stage
  `reportSplitStage 18480 J L` of the principal factor is bounded below independently of `L`:
  `high_cut_of_uniform_cover` states this as `4779·C·(2·D′) ≤ m·N₀` for all `L`, with `N₀` fixed.
  No such family is constructed here;
* `16·T·a ≤ G` (the margin `a/G` of the cut is at most `1/(16T)`), `1 ≤ G`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (prescribedStage)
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
open FloorFromMarginFactor (factor_denominator_positive)
open HighStageRootsRegion (region_coordinates enlarged_point_bounds)
open HighStageRootsRight (right_root_absurd)
open HighStageRootsSmall (size_of_length)
open HighStageRootsMargin (mesh_root_absurd)
open scoped Fm

variable {n : ℕ}

/-! ### The contexts of an entry of the list -/

/-- The context of an entry `ρ = entry R (var 0)` of a list in the enlarged rectangle, to the right
of the lowered cut (the antecedents of `highCut` and the negation of its conclusion). -/
abbrev cutContext (Γ : List (Fm PTm n)) (J T S X U a G : PTm n) (R : PTm (n+1)) :
    List (Fm PTm (n+1)) :=
  lt ((num 8*Syn.shift T+one)*(Syn.shift G*rawDen (entry R (var 0)))+
      (num 16*Syn.shift T)*(Syn.shift G*realNegative (entry R (var 0))))
    ((num 16*Syn.shift T)*(Syn.shift G*realPositive (Syn.shift J) (entry R (var 0))+
      Syn.shift a*rawDen (entry R (var 0)))) ::
  le (Syn.shift G*(Syn.shift S*imagNegative (entry R (var 0))))
    (Syn.shift G*(Syn.shift U*rawDen (entry R (var 0))+
      Syn.shift S*imagPositive (entry R (var 0)))+
      Syn.shift S*(Syn.shift a*rawDen (entry R (var 0)))) ::
  le (Syn.shift G*(Syn.shift S*imagPositive (entry R (var 0))))
    (Syn.shift G*(Syn.shift U*rawDen (entry R (var 0))+
      Syn.shift S*imagNegative (entry R (var 0)))+
      Syn.shift S*(Syn.shift a*rawDen (entry R (var 0)))) ::
  le (Syn.shift G*realPositive (Syn.shift J) (entry R (var 0)))
    (Syn.shift G*(two*rawDen (entry R (var 0))+realNegative (entry R (var 0)))+
      Syn.shift a*rawDen (entry R (var 0))) ::
  le (Syn.shift G*(Syn.shift X*rawDen (entry R (var 0))+
      Syn.shift S*realNegative (entry R (var 0))))
    (Syn.shift S*(Syn.shift G*realPositive (Syn.shift J) (entry R (var 0))+
      Syn.shift a*rawDen (entry R (var 0)))) ::
  lt (var 0) (length R) :: Γ.map Fm.shift

/-- The same context with `Re ρ < 2`. -/
abbrev leftContext (Γ : List (Fm PTm n)) (J T S X U a G : PTm n) (R : PTm (n+1)) :
    List (Fm PTm (n+1)) :=
  lt (realPositive (Syn.shift J) (entry R (var 0)))
    (two*rawDen (entry R (var 0))+realNegative (entry R (var 0))) ::
  cutContext Γ J T S X U a G R

/-- The root list of the principal split of the level `q` at the stage of the length term `L`,
under the binder of the entry. -/
abbrev stageRoots (q J L : PTm n) : PTm (n+1) :=
  PrincipalTaylorSplit.roots (Syn.shift q) (Syn.shift J)
    (reportSplitStage (Syn.shift q) (Syn.shift J) (Syn.shift L))

theorem shift_stage_roots (q J L : PTm n) :
    (Syn.shift (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) : PTm (n+1)) =
      stageRoots q J L := by
  simp only [stageRoots, Syn.shift, PrincipalTaylorSplit.subst_roots, subst_reportSplitStage]

theorem shift_one : (Syn.shift (one : PTm n) : PTm (n+1)) = one := by
  simp only [Syn.shift, PTm.subst_succ, PTm.subst_zero, one]

variable {Γ : List (Fm PTm n)}

/-! ### The cut from a contradiction in the context of an entry -/

/-- **The cut from a contradiction in the context of an entry right of the lowered cut.** -/
theorem high_cut_of_absurd (J T S X U R' a G : PTm n)
    (h : cutContext Γ J T S X U a G (Syn.shift R') ⊢[PRAAx] Fm.bot) :
    Γ ⊢[PRAAx] highCut J T S X U R' a G :=
  .allI (.impI (.impI (.impI (.impI (.impI ((lt_or_le _ _).orE (.botE _ h) Prf.hyp0))))))

/-- The side conditions under the binder: `1 ≤ G`, `1 ≤ T`, `1 ≤ S`, `U ≤ S·(J+1)`,
`16·T·a ≤ G`. -/
theorem shifted_guards (J T S U a G : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G) :
    Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift G) ⋏ (le one (Syn.shift T) ⋏
      (le one (Syn.shift S) ⋏ (le (Syn.shift U) (Syn.shift S*succ (Syn.shift J)) ⋏
        le ((num 16*Syn.shift T)*Syn.shift a) (Syn.shift G)))) := by
  have hU' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift U) (Syn.shift S*succ (Syn.shift J)) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_succ] using hU.shift
  have haG' : Γ.map Fm.shift ⊢[PRAAx] le ((num 16*Syn.shift T)*Syn.shift a) (Syn.shift G) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_num] using haG.shift
  exact .andI (Order.shift_one_le hG) (.andI (Order.shift_one_le hT)
    (.andI (Order.shift_one_le hS) (.andI hU' haG')))

/-- `8 ≤ L` under the binder. -/
theorem shifted_length (L : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    Γ.map Fm.shift ⊢[PRAAx] le (num 8) (Syn.shift L) := by
  simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_num] using hL.shift

/-! ### The strip `Re ≥ 2` -/

/-- **The cut from a contradiction for the entries with `Re ρ < 2`.** For the roots of the
principal split of the level `q` at the stage of an arbitrary length term `L ≥ 8`: an entry of the
enlarged rectangle with `Re ρ ≥ 2` is excluded by the lower bound `1/8` of the table on the
strip `2 ≤ Re s ≤ 4`. -/
theorem high_cut_of_left (q J L T S X U a G : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (h : leftContext Γ J T S X U a G (stageRoots q J L) ⊢[PRAAx] Fm.bot) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) a G := by
  refine high_cut_of_absurd J T S X U _ a G ?_
  rw [shift_stage_roots]
  let Δ := cutContext Γ J T S X U a G (stageRoots q J L)
  let ρ : PTm (n+1) := entry (stageRoots q J L) (var 0)
  have g : Δ ⊢[PRAAx] _ := (shifted_guards J T S U a G hG hT hS hU haG).wk.wk.wk.wk.wk.wk
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk.wk.wk.wk.wk.wk
  have hL' : Δ ⊢[PRAAx] le (num 8) (Syn.shift L) := (shifted_length L hL).wk.wk.wk.wk.wk.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (length (stageRoots q J L)) := Prf.hyp0.wk.wk.wk.wk.wk
  have rc := region_coordinates (Γ := Δ) (Syn.shift J) ρ (Syn.shift T) (Syn.shift S) (Syn.shift U)
    (Syn.shift a) (Syn.shift G) g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁
    g.andE₂.andE₂.andE₂.andE₂ Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  refine (lt_or_le (realPositive (Syn.shift J) ρ) (two*rawDen ρ+realNegative ρ)).orE h ?_
  exact right_root_absurd (Syn.shift q) (Syn.shift J) (Syn.shift L) (var 0) Fm.bot hq'.wk hL'.wk
    live.wk Prf.hyp0 (le_trans rc.andE₂.andE₁ (by ipra_le!)).wk rc.andE₂.andE₂.andE₁.wk
    rc.andE₂.andE₂.andE₂.wk

/-! ### The covering by a mesh with margins -/

/-- **A mesh with margins at the level 18480 that covers the roots of the region (hypothesis
schema).** All derivations are in the context `leftContext` of an entry `ρ` of the root list of
the principal split of the modulus one at the stage of `L`: `ρ` lies in the enlarged rectangle,
`1/2 + 1/(16T) − a/G < Re ρ < 2`. The terms may depend on the index `var 0` of the entry. -/
structure RootCover (Γ : List (Fm PTm n)) (J T S X U L a G : PTm n) where
  /-- The point with a margin selected for the entry. -/
  x : PTm (n+1)
  /-- The stage of the nonprincipal tables. -/
  κ : PTm (n+1)
  /-- The denominator of the radius `1/Dc` of the caps. -/
  Dc : PTm (n+1)
  /-- The margin `m/D` of the product table at the point. -/
  m : PTm (n+1)
  D : PTm (n+1)
  /-- The distance `e/F` from the entry to the point. -/
  e : PTm (n+1)
  F : PTm (n+1)
  point_canonical : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] canonical x
  radius_positive : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one Dc
  margin_positive : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one D
  step_positive : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one e
  distance_positive : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one F
  /-- The covering condition: the entry is within `e/F` of the selected point. -/
  cover : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx]
    distanceBounded (entry (stageRoots one J L) (var 0)) x e F
  /-- The distance is at most half the radius of the caps. -/
  step : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le (two*(Dc*e)) F
  /-- The caps of all tables about the point. -/
  caps : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx]
    capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel (Syn.shift J) κ
        (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)))
      (succ (count towerLevel)) x one Dc (charCap towerLevel (Syn.shift J))
  /-- The margin of the product table at the point. -/
  margin : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] lower
    (evaluate (characterTable towerLevel (Syn.shift J) κ
      (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L))) x) m D
  /-- The mesh is fine against the margin of the principal factor. -/
  room : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le
    (two*((num 8*(Dc*charCap towerLevel (Syn.shift J))*e)*
      (D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel)))) (m*F)

/-- **The cut of the roots of the stage of `L` from a covering mesh with margins**, under the
size condition `4779·C·(2·D′) < m·2^(prescribedStage 1 J L)`. -/
theorem high_cut_of_cover (J L T S X U a G : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (c : RootCover Γ J T S X U L a G)
    (size : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel (Syn.shift J))*
        (two*(c.D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel))))
      (c.m*unit (prescribedStage one (Syn.shift J) (Syn.shift L)))) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))
      a G := by
  refine high_cut_of_left one J L T S X U a G (le_refl one) hL hG hT hS hU haG ?_
  let Δ := leftContext Γ J T S X U a G (stageRoots one J L)
  let R : PTm (n+1) := PrincipalTaylorSplit.roots one (Syn.shift J)
    (reportSplitStage one (Syn.shift J) (Syn.shift L))
  have g : Δ ⊢[PRAAx] _ := (shifted_guards J T S U a G hG hT hS hU haG).wk.wk.wk.wk.wk.wk.wk
  have hL' : Δ ⊢[PRAAx] le (num 8) (Syn.shift L) := (shifted_length L hL).wk.wk.wk.wk.wk.wk.wk
  have live₀ : Δ ⊢[PRAAx] lt (var 0) (length (stageRoots one J L)) :=
    Prf.hyp0.wk.wk.wk.wk.wk.wk
  have right₀ : Δ ⊢[PRAAx] le
      (Syn.shift G*realPositive (Syn.shift J) (entry (stageRoots one J L) (var 0)))
      (Syn.shift G*(two*rawDen (entry (stageRoots one J L) (var 0))+
        realNegative (entry (stageRoots one J L) (var 0)))+
        Syn.shift a*rawDen (entry (stageRoots one J L) (var 0))) := Prf.hyp0.wk.wk.wk.wk
  have up₀ : Δ ⊢[PRAAx] le
      (Syn.shift G*(Syn.shift S*imagPositive (entry (stageRoots one J L) (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry (stageRoots one J L) (var 0))+
        Syn.shift S*imagNegative (entry (stageRoots one J L) (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry (stageRoots one J L) (var 0)))) :=
    Prf.hyp0.wk.wk.wk
  have down₀ : Δ ⊢[PRAAx] le
      (Syn.shift G*(Syn.shift S*imagNegative (entry (stageRoots one J L) (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry (stageRoots one J L) (var 0))+
        Syn.shift S*imagPositive (entry (stageRoots one J L) (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry (stageRoots one J L) (var 0)))) :=
    Prf.hyp0.wk.wk
  have cut₀ : Δ ⊢[PRAAx] lt
      ((num 8*Syn.shift T+one)*(Syn.shift G*rawDen (entry (stageRoots one J L) (var 0)))+
        (num 16*Syn.shift T)*(Syn.shift G*realNegative (entry (stageRoots one J L) (var 0))))
      ((num 16*Syn.shift T)*
        (Syn.shift G*realPositive (Syn.shift J) (entry (stageRoots one J L) (var 0))+
          Syn.shift a*rawDen (entry (stageRoots one J L) (var 0)))) := Prf.hyp0.wk
  have live₁ : Δ ⊢[PRAAx] lt (var 0) (length R) := by
    simpa only [stageRoots, shift_one] using live₀
  have right₁ : Δ ⊢[PRAAx] le (Syn.shift G*realPositive (Syn.shift J) (entry R (var 0)))
      (Syn.shift G*(two*rawDen (entry R (var 0))+realNegative (entry R (var 0)))+
        Syn.shift a*rawDen (entry R (var 0))) := by
    simpa only [stageRoots, shift_one] using right₀
  have up₁ : Δ ⊢[PRAAx] le (Syn.shift G*(Syn.shift S*imagPositive (entry R (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry R (var 0))+Syn.shift S*imagNegative (entry R (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry R (var 0)))) := by
    simpa only [stageRoots, shift_one] using up₀
  have down₁ : Δ ⊢[PRAAx] le (Syn.shift G*(Syn.shift S*imagNegative (entry R (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry R (var 0))+Syn.shift S*imagPositive (entry R (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry R (var 0)))) := by
    simpa only [stageRoots, shift_one] using down₀
  have cut₁ : Δ ⊢[PRAAx] lt
      ((num 8*Syn.shift T+one)*(Syn.shift G*rawDen (entry R (var 0)))+
        (num 16*Syn.shift T)*(Syn.shift G*realNegative (entry R (var 0))))
      ((num 16*Syn.shift T)*(Syn.shift G*realPositive (Syn.shift J) (entry R (var 0))+
        Syn.shift a*rawDen (entry R (var 0)))) := by
    simpa only [stageRoots, shift_one] using cut₀
  have near₀ : Δ ⊢[PRAAx] distanceBounded (entry (stageRoots one J L) (var 0)) c.x c.e c.F :=
    c.cover
  have near₁ : Δ ⊢[PRAAx] distanceBounded (entry R (var 0)) c.x c.e c.F := by
    simpa only [stageRoots, shift_one] using near₀
  have hc : Δ ⊢[PRAAx] canonical (entry R (var 0)) :=
    canonical_coefficient_at (principalRoots one (Syn.shift J) (Syn.shift L)) (var 0)
      (principal_roots_canonical one (Syn.shift J) (Syn.shift L) (le_refl one) hL') live₁
  have b := enlarged_point_bounds (Γ := Δ) (Syn.shift J) (entry R (var 0)) (Syn.shift T)
    (Syn.shift S) (Syn.shift U) (Syn.shift a) (Syn.shift G) hc g.andE₁ g.andE₂.andE₁
    g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂ right₁ up₁ down₁ cut₁
  exact mesh_root_absurd (Syn.shift J) (Syn.shift L) (var 0) c.κ c.x c.Dc c.m c.D c.e c.F Fm.bot
    hL' live₁ b.andE₁ b.andE₂.andE₁ b.andE₂.andE₂ c.point_canonical c.radius_positive
    c.margin_positive c.step_positive c.distance_positive near₁ c.step c.caps c.margin c.room size

/-- **The same with the size condition as a lower bound on the length term**:
`4779·C·(2·D′) ≤ m·L`. -/
theorem high_cut_of_cover_length (J L T S X U a G : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (c : RootCover Γ J T S X U L a G)
    (size : leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (Syn.shift J))*
        (two*(c.D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel))))
      (c.m*Syn.shift L)) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))
      a G :=
  high_cut_of_cover J L T S X U a G hL hG hT hS hU haG c
    (size_of_length (Syn.shift J) (Syn.shift L) _ c.m
      (Common.one_le_mul _ _
        (Common.one_le_mul _ _ (Common.one_le_succ (num 4778))
          (cost_cap_positive towerLevel (Syn.shift J) tower_positive))
        (Common.one_le_mul _ _ Common.one_le_two
          (factor_denominator_positive towerLevel (Syn.shift J) c.D c.margin_positive)))
      size)

/-- **The stage chosen last.** If a covering mesh with margins is given for every length term
`L` and, for one term `N₀`, its constants satisfy `4779·C·(2·D′) ≤ m·N₀` at every `L`, then the
cut holds for the roots of the stage of `L = N₀ + 8`. -/
theorem high_cut_of_uniform_cover (J T S X U a G N₀ : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (c : ∀ L : PTm n, RootCover Γ J T S X U L a G)
    (bound : ∀ L : PTm n, leftContext Γ J T S X U a G (stageRoots one J L) ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (Syn.shift J))*
        (two*((c L).D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel))))
      ((c L).m*Syn.shift N₀)) :
    Γ ⊢[PRAAx] highCut J T S X U
      (PrincipalTaylorSplit.roots one J (reportSplitStage one J (N₀+num 8))) a G := by
  have e : (Syn.shift (N₀+num 8) : PTm (n+1)) = Syn.shift N₀+num 8 := by
    simp only [Syn.shift, PTm.subst_add, PTm.subst_num]
  refine high_cut_of_cover_length J (N₀+num 8) T S X U a G (le_add_left (num 8) N₀) hG hT hS hU
    haG (c (N₀+num 8)) ?_
  rw [e]
  exact le_trans (bound (N₀+num 8))
    (mul_le_mul_left (c (N₀+num 8)).m (le_add_right (Syn.shift N₀) (num 8)))

/-! ### The report rectangle -/

section Report

variable (n₀ y : PTm n)

/-- **`HighStageCut` at the level `q` from a contradiction for the roots with `Re ρ < 2`.** -/
theorem high_stage_cut_of_left (q L a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hG : Γ ⊢[PRAAx] le one G)
    (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (h : leftContext Γ (reportJT q y) (reportLT n₀) (rectS n₀ y q) (rectX n₀ y q) (rectU n₀ y q)
      a G (stageRoots q (reportJT q y) L) ⊢[PRAAx] Fm.bot) :
    HighStageCut Γ n₀ y q (reportSplitStage q (reportJT q y) L) a G :=
  have geometry := rect_geometry n₀ y q hn₀ hq
  high_cut_of_left q (reportJT q y) L (reportLT n₀) (rectS n₀ y q) (rectX n₀ y q) (rectU n₀ y q)
    a G hq hL hG (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG h

/-- **`HighStageCut` at the modulus one from a covering mesh with margins at the level 18480.**
The high stage is `reportSplitStage 1 J L`, `J = reportJT 1 y`, for the length term `L` of the
covering. -/
theorem high_stage_cut_of_cover (L a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (c : RootCover Γ (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
      (rectU n₀ y one) L a G)
    (size : leftContext Γ (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
        (rectU n₀ y one) a G (stageRoots one (reportJT one y) L) ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel (Syn.shift (reportJT one y)))*
        (two*(c.D * pw (charCap towerLevel (Syn.shift (reportJT one y))) (count towerLevel))))
      (c.m*unit (prescribedStage one (Syn.shift (reportJT one y)) (Syn.shift L)))) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) L) a G :=
  have geometry := rect_geometry n₀ y one hn₀ (le_refl one)
  high_cut_of_cover (reportJT one y) L (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
    (rectU n₀ y one) a G hL hG
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG c size

/-- **The same with the size condition as a lower bound on the length term.** -/
theorem high_stage_cut_of_cover_length (L a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (c : RootCover Γ (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
      (rectU n₀ y one) L a G)
    (size : leftContext Γ (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
        (rectU n₀ y one) a G (stageRoots one (reportJT one y) L) ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (Syn.shift (reportJT one y)))*
        (two*(c.D * pw (charCap towerLevel (Syn.shift (reportJT one y))) (count towerLevel))))
      (c.m*Syn.shift L)) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) L) a G :=
  have geometry := rect_geometry n₀ y one hn₀ (le_refl one)
  high_cut_of_cover_length (reportJT one y) L (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
    (rectU n₀ y one) a G hL hG
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG c size

/-- **`HighStageCut` at a stage chosen last**: from a covering mesh with margins for every length
term whose constants are bounded by one term `N₀`. The stage is
`reportSplitStage 1 J (N₀ + 8)`. -/
theorem high_stage_cut_of_uniform_cover (a G N₀ : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (c : ∀ L : PTm n, RootCover Γ (reportJT one y) (reportLT n₀) (rectS n₀ y one)
      (rectX n₀ y one) (rectU n₀ y one) L a G)
    (bound : ∀ L : PTm n, leftContext Γ (reportJT one y) (reportLT n₀) (rectS n₀ y one)
        (rectX n₀ y one) (rectU n₀ y one) a G (stageRoots one (reportJT one y) L) ⊢[PRAAx] le
      ((num 4779*costCap towerLevel (Syn.shift (reportJT one y)))*
        (two*((c L).D * pw (charCap towerLevel (Syn.shift (reportJT one y)))
          (count towerLevel))))
      ((c L).m*Syn.shift N₀)) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) (N₀+num 8)) a G :=
  have geometry := rect_geometry n₀ y one hn₀ (le_refl one)
  high_cut_of_uniform_cover (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
    (rectU n₀ y one) a G N₀ hG
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG c bound

end Report

#print axioms high_cut_of_absurd
#print axioms high_cut_of_left
#print axioms high_cut_of_cover
#print axioms high_cut_of_cover_length
#print axioms high_cut_of_uniform_cover
#print axioms high_stage_cut_of_left
#print axioms high_stage_cut_of_cover
#print axioms high_stage_cut_of_cover_length
#print axioms high_stage_cut_of_uniform_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HighStageRootsCut
