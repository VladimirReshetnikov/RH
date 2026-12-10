import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsCut

/-!
# The cut of the roots of a free high stage: only the roots with `Re ρ < 1 − 1/W` remain

`CutTransferCut.highCut J T S X U R′ a G` (every entry of `R′` in the enlarged rectangle has
`Re ρ ≤ 1/2 + 1/(16T) − a/G`) was reduced by `HighStageRootsCut.high_cut_of_left` to a
contradiction in the context `leftContext` of an entry with `1/2 + 1/(16T) − a/G < Re ρ < 2`.
`RightHalfFloorRoot.right_half_root_absurd` excludes the entries with `Re ρ ≥ 1 − 1/W`,

    `W = stripWidth (shift q) (shift J) (shift J + 8)`

(a term in the level and the chart only), at every stage `reportSplitStage q J L` with
`cost q J · floorBound q J (J+8) ≤ 2^(prescribedStage q J L)`. Hence:

* `farContext Γ q J T S X U a G R`: `leftContext` together with `W·P + D < W·(D + N)`
  (`Re ρ < 1 − 1/W`) for the entry `ρ = entry R (var 0)`.

## Results

* `high_cut_of_far_left` (**the region `Re ≥ 1 − 1/W` is free**): for
  `R′ = roots q J (reportSplitStage q J L)`, `q ≥ 1`, `L ≥ 8`, under the side conditions of
  `high_cut_of_left` and the stage payment, the cut follows from `farContext … ⊢ ⊥`.
* `high_cut_of_far_left_length`: at `q = 1`, the payment as
  `cost 1 J · floorBound 1 J (J+8) ≤ 2·L` (a lower bound on the free length term).
* `FarRootCover Γ J T S X U L a G`: the hypothesis schema `HighStageRootsCut.RootCover` with every
  field stated in `farContext` (the covering mesh is required only for the entries with
  `1/2 + 1/(16T) − a/G < Re ρ < 1 − 1/W`).
* `high_cut_of_far_cover`: the cut at the modulus one from a `FarRootCover`, the stage payment and
  the size condition `4779·C·(2·D′) < m·2^(prescribedStage 1 J L)` of the covering.
* `high_stage_cut_of_far_left`, `high_stage_cut_of_far_left_length`, `high_stage_cut_of_far_cover`:
  the same as `CutTransferCut.HighStageCut` for the report rectangle.

Not proved here (explicit hypotheses): the contradiction in `farContext`, respectively the fields
of `FarRootCover` and its size condition (the analytic input for `1/2 + 1/(16T) − a/G < Re ρ <
1 − 1/W`); `1 ≤ G`, `16·T·a ≤ G`; the stage payment (a lower bound on the stage; at `q = 1` a lower
bound `cost·floorBound ≤ 2·L` on the length term). For the size condition of the covering to be a
lower bound on `L`, the margin of the covering must not deteriorate with `L`; that is not
addressed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorCut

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
open RHLevelTowerBudget (costCap)
open RHLevelTowerChain (towerLevel)
open RHRootGuardExclusion (rectS rectX rectU rect_geometry)
open CutTransferCut (highCut HighStageCut)
open HighStageRootsCut (cutContext leftContext stageRoots shift_one shifted_guards shifted_length
  high_cut_of_left)
open HighStageRootsRegion (region_coordinates enlarged_point_bounds)
open HighStageRootsSmall (stage_exceeds_length)
open HighStageRootsMargin (mesh_root_absurd)
open RightHalfFloorLine (stripWidth)
open RightHalfFloorRoot (floorBound right_half_root_absurd)
open RightHalfFloorShift (shifted_payment)
open scoped Fm

variable {n : ℕ}

/-- The context of an entry `ρ = entry R (var 0)` of a list in the enlarged rectangle with
`1/2 + 1/(16T) − a/G < Re ρ < 1 − 1/W`, `W = stripWidth (shift q) (shift J) (shift J + 8)`:
`leftContext` and `W·P + D < W·(D + N)`. -/
abbrev farContext (Γ : List (Fm PTm n)) (q J T S X U a G : PTm n) (R : PTm (n+1)) :
    List (Fm PTm (n+1)) :=
  lt (stripWidth (Syn.shift q) (Syn.shift J) (Syn.shift J+num 8)*
      realPositive (Syn.shift J) (entry R (var 0))+rawDen (entry R (var 0)))
    (stripWidth (Syn.shift q) (Syn.shift J) (Syn.shift J+num 8)*
      (rawDen (entry R (var 0))+realNegative (entry R (var 0)))) ::
  leftContext Γ J T S X U a G R

variable {Γ : List (Fm PTm n)}

/-! ### The region `Re ≥ 1 − 1/W` -/

/-- **The cut from a contradiction for the entries with `Re ρ < 1 − 1/W`.** For the roots of the
principal split of the level `q` at the stage of a length term `L ≥ 8` with
`cost q J · floorBound q J (J+8) ≤ 2^(prescribedStage q J L)`. -/
theorem high_cut_of_far_left (q J L T S X U a G : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*floorBound q J (J+num 8))
      (unit (prescribedStage q J L)))
    (h : farContext Γ q J T S X U a G (stageRoots q J L) ⊢[PRAAx] Fm.bot) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) a G := by
  refine high_cut_of_left q J L T S X U a G hq hL hG hT hS hU haG ?_
  let Δ := leftContext Γ J T S X U a G (stageRoots q J L)
  let ρ : PTm (n+1) := entry (stageRoots q J L) (var 0)
  let W : PTm (n+1) := stripWidth (Syn.shift q) (Syn.shift J) (Syn.shift J+num 8)
  have g : Δ ⊢[PRAAx] _ := (shifted_guards J T S U a G hG hT hS hU haG).wk.wk.wk.wk.wk.wk.wk
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk.wk.wk.wk.wk.wk.wk
  have hL' : Δ ⊢[PRAAx] le (num 8) (Syn.shift L) := (shifted_length L hL).wk.wk.wk.wk.wk.wk.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (length (stageRoots q J L)) := Prf.hyp0.wk.wk.wk.wk.wk.wk
  have e8 : (Syn.shift (J+num 8) : PTm (n+1)) = Syn.shift J+num 8 := by
    simp only [Syn.shift, PTm.subst_add, PTm.subst_num]
  have pay₀ := shifted_payment q J L (J+num 8) pay
  rw [e8] at pay₀
  have pay' : Δ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost (Syn.shift q) (Syn.shift J)*
        floorBound (Syn.shift q) (Syn.shift J) (Syn.shift J+num 8))
      (unit (prescribedStage (Syn.shift q) (Syn.shift J) (Syn.shift L))) :=
    pay₀.wk.wk.wk.wk.wk.wk.wk
  have rc := region_coordinates (Γ := Δ) (Syn.shift J) ρ (Syn.shift T) (Syn.shift S) (Syn.shift U)
    (Syn.shift a) (Syn.shift G) g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁
    g.andE₂.andE₂.andE₂.andE₂ Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk
  refine (lt_or_le (W*realPositive (Syn.shift J) ρ+rawDen ρ)
    (W*(rawDen ρ+realNegative ρ))).orE h ?_
  exact right_half_root_absurd (Syn.shift q) (Syn.shift J) (Syn.shift L) (var 0) Fm.bot hq'.wk
    hL'.wk live.wk Prf.hyp0 (le_trans rc.andE₂.andE₁ (by ipra_le!)).wk rc.andE₂.andE₂.andE₁.wk
    rc.andE₂.andE₂.andE₂.wk pay'.wk

/-- **The same at the modulus one, with the stage payment as a lower bound on the length term**:
`cost 1 J · floorBound 1 J (J+8) ≤ 2·L`. -/
theorem high_cut_of_far_left_length (J L T S X U a G : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one J*floorBound one J (J+num 8)) (two*L))
    (h : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] Fm.bot) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))
      a G :=
  high_cut_of_far_left one J L T S X U a G (le_refl one) hL hG hT hS hU haG
    (le_trans pay (stage_exceeds_length J L)) h

/-! ### The covering by a mesh with margins, left of `1 − 1/W` only -/

/-- **A mesh with margins at the level 18480 that covers the roots with
`1/2 + 1/(16T) − a/G < Re ρ < 1 − 1/W` (hypothesis schema).** The fields of
`HighStageRootsCut.RootCover`, stated in `farContext` at the modulus one. -/
structure FarRootCover (Γ : List (Fm PTm n)) (J T S X U L a G : PTm n) where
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
  point_canonical : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] canonical x
  radius_positive : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one Dc
  margin_positive : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one D
  step_positive : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one e
  distance_positive : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] le one F
  /-- The covering condition: the entry is within `e/F` of the selected point. -/
  cover : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx]
    distanceBounded (entry (stageRoots one J L) (var 0)) x e F
  /-- The distance is at most half the radius of the caps. -/
  step : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] le (two*(Dc*e)) F
  /-- The caps of all tables about the point. -/
  caps : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx]
    capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel (Syn.shift J) κ
        (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L)))
      (succ (count towerLevel)) x one Dc (charCap towerLevel (Syn.shift J))
  /-- The margin of the product table at the point. -/
  margin : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] lower
    (evaluate (characterTable towerLevel (Syn.shift J) κ
      (reportSplitStage towerLevel (Syn.shift J) (Syn.shift L))) x) m D
  /-- The mesh is fine against the margin of the principal factor. -/
  room : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] le
    (two*((num 8*(Dc*charCap towerLevel (Syn.shift J))*e)*
      (D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel)))) (m*F)

/-- **The cut of the roots of the stage of `L` from a covering mesh left of `1 − 1/W`**, under the
stage payment of the right half and the size condition of the covering. -/
theorem high_cut_of_far_cover (J L T S X U a G : PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (haG : Γ ⊢[PRAAx] le ((num 16*T)*a) G)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one J*floorBound one J (J+num 8))
      (unit (prescribedStage one J L)))
    (c : FarRootCover Γ J T S X U L a G)
    (size : farContext Γ one J T S X U a G (stageRoots one J L) ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel (Syn.shift J))*
        (two*(c.D * pw (charCap towerLevel (Syn.shift J)) (count towerLevel))))
      (c.m*unit (prescribedStage one (Syn.shift J) (Syn.shift L)))) :
    Γ ⊢[PRAAx] highCut J T S X U (PrincipalTaylorSplit.roots one J (reportSplitStage one J L))
      a G := by
  refine high_cut_of_far_left one J L T S X U a G (le_refl one) hL hG hT hS hU haG pay ?_
  let Δ := farContext Γ one J T S X U a G (stageRoots one J L)
  let R : PTm (n+1) := PrincipalTaylorSplit.roots one (Syn.shift J)
    (reportSplitStage one (Syn.shift J) (Syn.shift L))
  have g : Δ ⊢[PRAAx] _ := (shifted_guards J T S U a G hG hT hS hU haG).wk.wk.wk.wk.wk.wk.wk.wk
  have hL' : Δ ⊢[PRAAx] le (num 8) (Syn.shift L) :=
    (shifted_length L hL).wk.wk.wk.wk.wk.wk.wk.wk
  have live₀ : Δ ⊢[PRAAx] lt (var 0) (length (stageRoots one J L)) :=
    Prf.hyp0.wk.wk.wk.wk.wk.wk.wk
  have right₀ : Δ ⊢[PRAAx] le
      (Syn.shift G*realPositive (Syn.shift J) (entry (stageRoots one J L) (var 0)))
      (Syn.shift G*(two*rawDen (entry (stageRoots one J L) (var 0))+
        realNegative (entry (stageRoots one J L) (var 0)))+
        Syn.shift a*rawDen (entry (stageRoots one J L) (var 0))) := Prf.hyp0.wk.wk.wk.wk.wk
  have up₀ : Δ ⊢[PRAAx] le
      (Syn.shift G*(Syn.shift S*imagPositive (entry (stageRoots one J L) (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry (stageRoots one J L) (var 0))+
        Syn.shift S*imagNegative (entry (stageRoots one J L) (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry (stageRoots one J L) (var 0)))) :=
    Prf.hyp0.wk.wk.wk.wk
  have down₀ : Δ ⊢[PRAAx] le
      (Syn.shift G*(Syn.shift S*imagNegative (entry (stageRoots one J L) (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry (stageRoots one J L) (var 0))+
        Syn.shift S*imagPositive (entry (stageRoots one J L) (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry (stageRoots one J L) (var 0)))) :=
    Prf.hyp0.wk.wk.wk
  have cut₀ : Δ ⊢[PRAAx] lt
      ((num 8*Syn.shift T+one)*(Syn.shift G*rawDen (entry (stageRoots one J L) (var 0)))+
        (num 16*Syn.shift T)*(Syn.shift G*realNegative (entry (stageRoots one J L) (var 0))))
      ((num 16*Syn.shift T)*
        (Syn.shift G*realPositive (Syn.shift J) (entry (stageRoots one J L) (var 0))+
          Syn.shift a*rawDen (entry (stageRoots one J L) (var 0)))) := Prf.hyp0.wk.wk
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

/-! ### The report rectangle -/

section Report

variable (n₀ y : PTm n)

/-- **`HighStageCut` at the level `q` from a contradiction for the roots with
`Re ρ < 1 − 1/W`.** -/
theorem high_stage_cut_of_far_left (q L a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hG : Γ ⊢[PRAAx] le one G)
    (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost q (reportJT q y)*
        floorBound q (reportJT q y) (reportJT q y+num 8))
      (unit (prescribedStage q (reportJT q y) L)))
    (h : farContext Γ q (reportJT q y) (reportLT n₀) (rectS n₀ y q) (rectX n₀ y q) (rectU n₀ y q)
      a G (stageRoots q (reportJT q y) L) ⊢[PRAAx] Fm.bot) :
    HighStageCut Γ n₀ y q (reportSplitStage q (reportJT q y) L) a G :=
  have geometry := rect_geometry n₀ y q hn₀ hq
  high_cut_of_far_left q (reportJT q y) L (reportLT n₀) (rectS n₀ y q) (rectX n₀ y q)
    (rectU n₀ y q) a G hq hL hG (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG pay h

/-- **The same at the modulus one with the payment as a lower bound on the length term.** -/
theorem high_stage_cut_of_far_left_length (L a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hG : Γ ⊢[PRAAx] le one G)
    (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one (reportJT one y)*
        floorBound one (reportJT one y) (reportJT one y+num 8)) (two*L))
    (h : farContext Γ one (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
      (rectU n₀ y one) a G (stageRoots one (reportJT one y) L) ⊢[PRAAx] Fm.bot) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) L) a G :=
  high_stage_cut_of_far_left n₀ y one L a G hn₀ (le_refl one) hL hG haG
    (le_trans pay (stage_exceeds_length (reportJT one y) L)) h

/-- **`HighStageCut` at the modulus one from a covering mesh left of `1 − 1/W`.** -/
theorem high_stage_cut_of_far_cover (L a G : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (haG : Γ ⊢[PRAAx] le ((num 16*reportLT n₀)*a) G)
    (pay : Γ ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one (reportJT one y)*
        floorBound one (reportJT one y) (reportJT one y+num 8))
      (unit (prescribedStage one (reportJT one y) L)))
    (c : FarRootCover Γ (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
      (rectU n₀ y one) L a G)
    (size : farContext Γ one (reportJT one y) (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
        (rectU n₀ y one) a G (stageRoots one (reportJT one y) L) ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel (Syn.shift (reportJT one y)))*
        (two*(c.D * pw (charCap towerLevel (Syn.shift (reportJT one y))) (count towerLevel))))
      (c.m*unit (prescribedStage one (Syn.shift (reportJT one y)) (Syn.shift L)))) :
    HighStageCut Γ n₀ y one (reportSplitStage one (reportJT one y) L) a G :=
  have geometry := rect_geometry n₀ y one hn₀ (le_refl one)
  high_cut_of_far_cover (reportJT one y) L (reportLT n₀) (rectS n₀ y one) (rectX n₀ y one)
    (rectU n₀ y one) a G hL hG
    (le_trans (Common.one_le_succ (num 7)) (report_length_paid n₀ hn₀))
    geometry.andE₁ geometry.andE₂.andE₂ haG pay c size

end Report

#print axioms high_cut_of_far_left
#print axioms high_cut_of_far_left_length
#print axioms high_cut_of_far_cover
#print axioms high_stage_cut_of_far_left
#print axioms high_stage_cut_of_far_left_length
#print axioms high_stage_cut_of_far_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorCut
