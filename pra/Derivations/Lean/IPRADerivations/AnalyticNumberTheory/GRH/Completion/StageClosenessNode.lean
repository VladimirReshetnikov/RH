import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageCloseness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangeSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginNode

/-!
# Closeness of the stored principal tables of two stages at the nodes of the report scan

Notation. `J S H j w` are arbitrary terms, `z = chartPoint (vertexCenter J S H j) w` is a node of
the report scan, `T_k = PrincipalTaylorSplit.source q J k` the stored principal table of the
level `q` at the stage `k`, `E(q) = StageClosenessLater.stageCost q J`, `Q = towerLevel`
(the numeral 18480), `kp` an arbitrary term and `r = reportSplitStage Q J L`
(`r + 1 = prescribedStage Q J L`).

## Results

At a node with `1 ≤ S`, `H ≤ J + 8`, `j ≤ 2HS`, `|w| ≤ 1`:

* `node_closeness_of_radius`, `node_closeness_le_of_radius`: the two statements below at a node
  with `Re s ≥ 1/2` and `|z| ≤ A − 1/4` (`A = anchor J`; hypothesis `hrad`, the conclusion of
  `CountedDiskPrincipalMeshActiveRadius.eligible_active_radius` at an eligible node). No upper
  bound for `Re s` is used.

At a node with, in addition, `1/2 ≤ Re s ≤ 1` (`RHLevelChangeSmall.node_guards` derives the bounds
on the point from these):

* `node_closeness`: `|T_k(z) − T_{k′}(z)| ≤ E(q)/2^k + E(q)/2^(k′)` for `q ≥ 1` and all `k`, `k′`.
* `node_closeness_le`: `|T_k(z) − T_{k′}(z)| ≤ 2E(q)/2^k` for `k ≤ k′`.
* `close_at_node`: the hypothesis `close` of `FloorFromMarginNode.node_margin_absurd_close` at
  the point `x = z`, for an arbitrary stage `kp`,

      `|T_{kp+1}(z) − T_{r+1}(z)| ≤ e/F`,  `e = E(Q)·2^(r+1) + E(Q)·2^(kp+1)`,
      `F = 2^(kp+1)·2^(r+1)`.

* `close_at_point`: the same at a point `x ≐ z`.
* `close_later`: for `r ≤ kp`, `|T_{kp+1}(z) − T_{r+1}(z)| ≤ 2E(Q)/2^(r+1)`.
* `close_earlier`: for `kp ≤ r`, `|T_{kp+1}(z) − T_{r+1}(z)| ≤ 2E(Q)/2^(kp+1)`.
* `node_margin_absurd_stage`: `node_margin_absurd_close` with its hypothesis `close` discharged,
  at `x = z` and an arbitrary stage `kp`.
* `node_margin_absurd_later`: the same for `r ≤ kp`, with the error `2E(Q)/2^(r+1)`.

Not proved here: the SIZE inequality of the join (hypothesis `size`, now with the explicit `e`
and `F`), the margin `low` and the caps `caps` of `node_margin_absurd_close`; closeness at a point
`x` that is not derivably equal to the node (the tables are compared at one point only); and
nodes with `Re s < 1/2` or `Re s > 1` (the bounds of `node_guards`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageClosenessNode

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (chart_readback coordinate_bound imaginaryNegative
  imaginaryPositive realNumerator)
open CountedDiskPrincipalBoundaryPhase (chart_phase_bound)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianRationalReciprocal (bound_congr)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate positive_product qadd_canonical)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalTranslation (evaluate_congr)
open GeneratedExponentTables (count)
open FarRightSums (ordinals)
open MarginFamilyCap (capBlocks)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RHLevelChangeSmall (node_guards height_le_anchor)
open RHLevelTowerBudget (costCap)
open RHLevelTowerChain (towerLevel tower_positive)
open RHSourceFloorRegion (failedFloorAt)
open FloorFromMarginNode (node_margin_absurd_close)
open StageClosenessLater (stageCost)
open StageCloseness (stage_closeness stage_closeness_le)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Node

variable (J S H j w : PTm n)

/-- **Two arbitrary stages at a node with `Re s ≥ 1/2` and `|z| ≤ A − 1/4`.** -/
theorem node_closeness_of_radius (q k k' : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hrad : Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w)
      (monus (num 4*anchor J) one) (num 4)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (chartPoint (vertexCenter J S H j) w))
      (evaluate (source q J k') (chartPoint (vertexCenter J S H j) w))
      (stageCost q J*unit k'+stageCost q J*unit k) (unit k*unit k') :=
  let z := chartPoint (vertexCenter J S H j) w; let E := rawDen z; let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z; let tn := imaginaryNegative z
  let read := chart_readback J S H j w hS hH hj hw
  let hA := height_le_anchor J H hH
  let query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  distance_congr (evaluate_congr (.eqRefl _) query) (evaluate_congr (.eqRefl _) query)
    (.eqRefl _) (.eqRefl _)
    (stage_closeness q J a E tp tn E k k' hq read.andE₁ read.andE₁ hhalf
      (bounded_radius_mono_one hA (chart_phase_bound J S H j w hS hH hj hw))
      (bounded_radius_mono_one hA (coordinate_bound J S H j w hS hH hj hw))
      (bound_congr query.eqSymm (quarter_numerator J) (.eqRefl _) hrad))

/-- **Two ordered stages at a node with `Re s ≥ 1/2` and `|z| ≤ A − 1/4`.** -/
theorem node_closeness_le_of_radius (q k k' : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hrad : Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) w)
      (monus (num 4*anchor J) one) (num 4))
    (hk : Γ ⊢[PRAAx] le k k') :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (chartPoint (vertexCenter J S H j) w))
      (evaluate (source q J k') (chartPoint (vertexCenter J S H j) w))
      (two*stageCost q J) (unit k) :=
  let z := chartPoint (vertexCenter J S H j) w; let E := rawDen z; let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z; let tn := imaginaryNegative z
  let read := chart_readback J S H j w hS hH hj hw
  let hA := height_le_anchor J H hH
  let query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  distance_congr (evaluate_congr (.eqRefl _) query) (evaluate_congr (.eqRefl _) query)
    (.eqRefl _) (.eqRefl _)
    (stage_closeness_le q J a E tp tn E k k' hq read.andE₁ read.andE₁ hhalf
      (bounded_radius_mono_one hA (chart_phase_bound J S H j w hS hH hj hw))
      (bounded_radius_mono_one hA (coordinate_bound J S H j w hS hH hj hw))
      (bound_congr query.eqSymm (quarter_numerator J) (.eqRefl _) hrad) hk)

/-- **Two arbitrary stages at a node with `1/2 ≤ Re s ≤ 1`.** -/
theorem node_closeness (q k k' : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w))) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (chartPoint (vertexCenter J S H j) w))
      (evaluate (source q J k') (chartPoint (vertexCenter J S H j) w))
      (stageCost q J*unit k'+stageCost q J*unit k) (unit k*unit k') :=
  let z := chartPoint (vertexCenter J S H j) w; let E := rawDen z; let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z; let tn := imaginaryNegative z
  let read := chart_readback J S H j w hS hH hj hw
  let g := node_guards J S H j w hS hH hj hw hhalf hab
  let query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  distance_congr (evaluate_congr (.eqRefl _) query) (evaluate_congr (.eqRefl _) query)
    (.eqRefl _) (.eqRefl _)
    (stage_closeness q J a E tp tn E k k' hq read.andE₁ read.andE₁ hhalf
      g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂)

/-- **Two ordered stages at a node**: the accuracy of the coarser stage. -/
theorem node_closeness_le (q k k' : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hk : Γ ⊢[PRAAx] le k k') :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (chartPoint (vertexCenter J S H j) w))
      (evaluate (source q J k') (chartPoint (vertexCenter J S H j) w))
      (two*stageCost q J) (unit k) :=
  let z := chartPoint (vertexCenter J S H j) w; let E := rawDen z; let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z; let tn := imaginaryNegative z
  let read := chart_readback J S H j w hS hH hj hw
  let g := node_guards J S H j w hS hH hj hw hhalf hab
  let query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  distance_congr (evaluate_congr (.eqRefl _) query) (evaluate_congr (.eqRefl _) query)
    (.eqRefl _) (.eqRefl _)
    (stage_closeness_le q J a E tp tn E k k' hq read.andE₁ read.andE₁ hhalf
      g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂ hk)

/-! ### The form consumed by the join at a node -/

/-- **The hypothesis `close` of `node_margin_absurd_close` at the node, for an arbitrary stage
`kp` of the principal table of the level 18480.** -/
theorem close_at_node (L kp : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w))) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (source towerLevel J (succ kp)) (chartPoint (vertexCenter J S H j) w))
      (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
        (chartPoint (vertexCenter J S H j) w))
      (stageCost towerLevel J*unit (succ (reportSplitStage towerLevel J L))+
        stageCost towerLevel J*unit (succ kp))
      (unit (succ kp)*unit (succ (reportSplitStage towerLevel J L))) :=
  node_closeness J S H j w towerLevel (succ kp) (succ (reportSplitStage towerLevel J L))
    tower_positive hS hH hj hw hhalf hab

/-- **The same at a point derivably equal to the node.** -/
theorem close_at_point (L kp x : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (ex : Γ ⊢[PRAAx] x ≐ chartPoint (vertexCenter J S H j) w) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (source towerLevel J (succ kp)) x)
      (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
        (chartPoint (vertexCenter J S H j) w))
      (stageCost towerLevel J*unit (succ (reportSplitStage towerLevel J L))+
        stageCost towerLevel J*unit (succ kp))
      (unit (succ kp)*unit (succ (reportSplitStage towerLevel J L))) :=
  distance_congr (evaluate_congr (.eqRefl _) ex.eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (close_at_node J S H j w L kp hS hH hj hw hhalf hab)

/-- **A later stage `kp ≥ r`**: `|T_{kp+1}(z) − T_{r+1}(z)| ≤ 2E/2^(r+1)`. -/
theorem close_later (L kp : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hkp : Γ ⊢[PRAAx] le (reportSplitStage towerLevel J L) kp) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (source towerLevel J (succ kp)) (chartPoint (vertexCenter J S H j) w))
      (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
        (chartPoint (vertexCenter J S H j) w))
      (two*stageCost towerLevel J) (unit (succ (reportSplitStage towerLevel J L))) :=
  distance_symmetric _ _ _ _ (unit_positive _)
    (node_closeness_le J S H j w towerLevel (succ (reportSplitStage towerLevel J L)) (succ kp)
      tower_positive hS hH hj hw hhalf hab (Order.succ_le_succ hkp))

/-- **An earlier stage `kp ≤ r`**: `|T_{kp+1}(z) − T_{r+1}(z)| ≤ 2E/2^(kp+1)`. -/
theorem close_earlier (L kp : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hkp : Γ ⊢[PRAAx] le kp (reportSplitStage towerLevel J L)) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (source towerLevel J (succ kp)) (chartPoint (vertexCenter J S H j) w))
      (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
        (chartPoint (vertexCenter J S H j) w))
      (two*stageCost towerLevel J) (unit (succ kp)) :=
  node_closeness_le J S H j w towerLevel (succ kp) (succ (reportSplitStage towerLevel J L))
    tower_positive hS hH hj hw hhalf hab (Order.succ_le_succ hkp)

/-! ### The join with the closeness discharged -/

/-- **The join against the product table of an arbitrary principal stage `kp`, at the node.**
`FloorFromMarginNode.node_margin_absurd_close` at `x = z` with its hypothesis `close` derived. -/
theorem node_margin_absurd_stage (L k kp Dc a D : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (failed : Γ ⊢[PRAAx] failedFloorAt one J L S H j w)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel J k kp) (succ (count towerLevel))
      (chartPoint (vertexCenter J S H j) w) one Dc (charCap towerLevel J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable towerLevel J k kp)
      (chartPoint (vertexCenter J S H j) w)) a D)
    (size : Γ ⊢[PRAAx] lt
      (((stageCost towerLevel J*unit (succ (reportSplitStage towerLevel J L))+
            stageCost towerLevel J*unit (succ kp))*unit (prescribedStage one J L)+
          (num 4779*costCap towerLevel J)*
            (unit (succ kp)*unit (succ (reportSplitStage towerLevel J L))))*
        (D * pw (charCap towerLevel J) (count towerLevel)))
      (a*((unit (succ kp)*unit (succ (reportSplitStage towerLevel J L)))*
        unit (prescribedStage one J L)))) :
    Γ ⊢[PRAAx] φ :=
  node_margin_absurd_close J L S H j w k kp Dc a D (chartPoint (vertexCenter J S H j) w)
    (stageCost towerLevel J*unit (succ (reportSplitStage towerLevel J L))+
      stageCost towerLevel J*unit (succ kp))
    (unit (succ kp)*unit (succ (reportSplitStage towerLevel J L))) φ
    hL hS hH hj hw hhalf hab failed (qadd_canonical _ _) hDc hD
    (positive_product _ _ (unit_positive _) (unit_positive _)) caps low
    (close_at_node J S H j w L kp hS hH hj hw hhalf hab) size

/-- **The join against the product table of a later principal stage `kp ≥ r`, at the node**, with
the error `2E/2^(r+1)` of the stage of the report. -/
theorem node_margin_absurd_later (L k kp Dc a D : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (failed : Γ ⊢[PRAAx] failedFloorAt one J L S H j w)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (hkp : Γ ⊢[PRAAx] le (reportSplitStage towerLevel J L) kp)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel J k kp) (succ (count towerLevel))
      (chartPoint (vertexCenter J S H j) w) one Dc (charCap towerLevel J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable towerLevel J k kp)
      (chartPoint (vertexCenter J S H j) w)) a D)
    (size : Γ ⊢[PRAAx] lt
      (((two*stageCost towerLevel J)*unit (prescribedStage one J L)+
          (num 4779*costCap towerLevel J)*unit (succ (reportSplitStage towerLevel J L)))*
        (D * pw (charCap towerLevel J) (count towerLevel)))
      (a*(unit (succ (reportSplitStage towerLevel J L))*unit (prescribedStage one J L)))) :
    Γ ⊢[PRAAx] φ :=
  node_margin_absurd_close J L S H j w k kp Dc a D (chartPoint (vertexCenter J S H j) w)
    (two*stageCost towerLevel J) (unit (succ (reportSplitStage towerLevel J L))) φ
    hL hS hH hj hw hhalf hab failed (qadd_canonical _ _) hDc hD (unit_positive _) caps low
    (close_later J S H j w L kp hS hH hj hw hhalf hab hkp) size

end Node

#print axioms node_closeness_of_radius
#print axioms node_closeness_le_of_radius
#print axioms node_closeness
#print axioms node_closeness_le
#print axioms close_at_node
#print axioms close_at_point
#print axioms close_later
#print axioms close_earlier
#print axioms node_margin_absurd_stage
#print axioms node_margin_absurd_later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageClosenessNode
