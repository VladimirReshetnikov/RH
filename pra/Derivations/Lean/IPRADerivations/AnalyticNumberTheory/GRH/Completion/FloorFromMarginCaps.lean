import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalCoordinates

/-!
# The caps of the tables of all characters about a node of the report scan

`MarginFamilyCharacters.character_caps` caps the `count q + 1` scheduled tables of the characters
modulo `q` by `M = charCap q J` on the disk of radius `1/Dc` about a point `x` whose position in
the inner disk of the principal table is given over the denominator `8`: `|x| ≤ Rp/8` with
`Rp·Dc + 8 ≤ (8·A − 3)·Dc`, `A = anchor J`. The integer `Rp` is then at most `8·A − 4`, so that
statement reaches the points with `|x| ≤ A − 1/2` only (`RealSegmentVertex.real_caps`, `Dc = 8`).

A node `z = chartPoint (vertexCenter J S H j) u` of the report scan with `1/2 ≤ Re s ≤ 1` is
within `1/2` of its margin point `m = 1 + it` (`RHLargeValueMargin.node_half`), and
`|m| ≤ A − 39/40` (`margin_radius`); hence `|z| ≤ A − 19/40`, which is larger than `A − 1/2`.
This module states the caps with the position of the point over an arbitrary denominator `B`.

## Results

* `principal_centre_cap`: the principal table `PrincipalTaylorSplit.source q J kp` is capped by
  `charCap q J` on `|w| ≤ 1/Dc` about `x`, if `|x| ≤ Rp/B`, `Rp·Dc + B ≤ I·Dc` and
  `8·I ≤ (8·A − 3)·B` (the disk `|x| ≤ Rp/B` enlarged by `1/Dc` lies in `|·| ≤ I/B`, which lies in
  the inner disk).
* `character_caps_wide`: `MarginFamilyCap.capBlocks` for all tables, with the principal position
  in that form and the nonprincipal one as in `character_caps`.
* `node_position`: `|z| ≤ (40·A − 19)/40` at a node with `1 ≤ S`, `H ≤ J + 8`, `j ≤ 2HS`,
  `|u| ≤ 1`, `1/2 ≤ Re s ≤ 1`.
* `wide_caps`: for `q = succ (pred q)` and a point with `|x| ≤ (40·A − 19)/40`, all tables are
  capped by `charCap q J` on the disk of radius `1/10` about `x`
  (`A − 19/40 + 1/10 = A − 3/8`, the radius of the inner disk of the principal table).
* `node_caps`: hence the caps of all tables about every such node, with `Dc = 10`.

Not proved here (explicit hypotheses): `q = succ (pred q)`; in `node_position` the node facts
displayed. The cap `charCap q J` is the stage-independent cap of `MarginFamilyCharacters`; no
smaller cap near the point is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (block)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalPhysicalCoordinates (chart_height)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalHorner (evaluate qadd qadd_canonical)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono norm_from_distance_same)
open GeneratedExponentTables (count)
open ChartDictionaryAffine (centreCap)
open PrincipalTaylorActiveRadius (three_le_eight_anchor)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open FarRightSums (ordinals)
open MarginFamilyCap (capBlocks centre_cap_congr)
open MarginFamilyCharacters (charTableF charData charCap block_cases nonprincipal_centre_cap
  disk_point)
open RHLargeValueMargin (marginPoint margin_radius margin_fit node_half)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The principal table, with the position over an arbitrary denominator -/

theorem principal_cap_point (q J kp x w Rp B Dc I : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] le one B) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hx : Γ ⊢[PRAAx] bounded x Rp B) (hw : Γ ⊢[PRAAx] bounded w one Dc)
    (fit : Γ ⊢[PRAAx] le (Rp*Dc+B) (I*Dc))
    (inner : Γ ⊢[PRAAx] le (I*num 8) (PrincipalRightUniformDerivative.innerNumerator J*B)) :
    Γ ⊢[PRAAx] bounded (evaluate (PrincipalTaylorSplit.source q J kp) (qadd x w)) (charCap q J)
      one :=
  bounded_radius_mono_same (le_refl one)
    (le_add_left (PrincipalRightUniformDerivative.normCap q J)
      (RetainedTaylorUniformValueBound.cap q J))
    (PrincipalRightUniformDerivative.scheduled_bound q J kp (qadd x w) hq
      (bounded_radius_mono (qadd x w) I B (PrincipalRightUniformDerivative.innerNumerator J)
        (num 8) hB (Common.one_le_succ (num 7)) inner (disk_point x w Rp Dc I B hB hDc hx hw fit))
      (qadd_canonical _ _))

/-- **The cap of the principal scheduled table about a point of the disk `|x| ≤ Rp/B`.** -/
theorem principal_centre_cap (q J kp x Rp B Dc I : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hB : Γ ⊢[PRAAx] le one B) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hx : Γ ⊢[PRAAx] bounded x Rp B)
    (fit : Γ ⊢[PRAAx] le (Rp*Dc+B) (I*Dc))
    (inner : Γ ⊢[PRAAx] le (I*num 8) (PrincipalRightUniformDerivative.innerNumerator J*B)) :
    Γ ⊢[PRAAx] centreCap (PrincipalTaylorSplit.source q J kp) x one Dc (charCap q J) one := by
  unfold centreCap; ipra_enter [hw] with [hq, hB, hDc, hx, fit, inner]
  exact principal_cap_point _ _ _ _ (var 0) _ _ _ _ hq hB hDc hx hw fit inner

/-! ### All tables -/

theorem block_cap (q J k kp x Rn Rp B Dc I o : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hB : Γ ⊢[PRAAx] le one B)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (hxn : Γ ⊢[PRAAx] bounded x Rn (num 128))
    (fitn : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc))
    (hxp : Γ ⊢[PRAAx] bounded x Rp B)
    (fitp : Γ ⊢[PRAAx] le (Rp*Dc+B) (I*Dc))
    (inner : Γ ⊢[PRAAx] le (I*num 8) (PrincipalRightUniformDerivative.innerNumerator J*B)) :
    Γ ⊢[PRAAx] centreCap (block charTableF (ordinals (succ (count q))) (charData q J k kp) o) x
      one Dc (charCap q J) one := by
  refine .orE (block_cases q J k kp o ho) ?_ ?_
  · ipra_branch hb with [hq, hDc, hxn, fitn]
    exact centre_cap_congr _ _ _ _ _ hb.andE₂.eqSymm
      (nonprincipal_centre_cap q o J k x Rn Dc hq hb.andE₁ hDc hxn fitn)
  · ipra_branch hb with [hq, hB, hDc, hxp, fitp, inner]
    exact centre_cap_congr _ _ _ _ _ hb.eqSymm
      (principal_centre_cap q J (succ kp) x Rp B Dc I (Common.one_le_of_pos hq) hB hDc hxp fitp
        inner)

/-- **The caps of the tables of all characters**, with the position of the point in the inner
disk of the principal table over an arbitrary denominator `B`. -/
theorem character_caps_wide (q J k kp x Rn Rp B Dc I : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hB : Γ ⊢[PRAAx] le one B)
    (hDc : Γ ⊢[PRAAx] le one Dc)
    (hxn : Γ ⊢[PRAAx] bounded x Rn (num 128))
    (fitn : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc))
    (hxp : Γ ⊢[PRAAx] bounded x Rp B)
    (fitp : Γ ⊢[PRAAx] le (Rp*Dc+B) (I*Dc))
    (inner : Γ ⊢[PRAAx] le (I*num 8) (PrincipalRightUniformDerivative.innerNumerator J*B)) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J) := by
  unfold capBlocks; ipra_enter [ho] with [hq, hB, hDc, hxn, fitn, hxp, fitp, inner]
  exact block_cap _ _ _ _ _ _ _ _ _ _ (var 0) ho hq hB hDc hxn fitn hxp fitp inner

/-! ### The position of a node -/

/-- **The position of a node with `1/2 ≤ Re s ≤ 1`**: `|z| ≤ (40·anchor J − 19)/40`. -/
theorem node_position (J S H j u : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u))) :
    Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) u)
      (monus (num 40*anchor J) (num 39)+num 20) (num 40) := by
  have h40 : Γ ⊢[PRAAx] le one (num 40) := Common.one_le_succ (num 39)
  have hz := chart_query_radius J S H j u hS hH hj hu
  have box := chart_height J S H j u hS hH hj hu
  have mr := margin_radius J H (chartPoint (vertexCenter J S H j) u) hH box
  have nh := node_half J H (chartPoint (vertexCenter J S H j) u) hz box hhalf hab
  have d40 : Γ ⊢[PRAAx] distanceBounded (chartPoint (vertexCenter J S H j) u)
      (marginPoint J H (chartPoint (vertexCenter J S H j) u)) (num 20) (num 40) :=
    distance_radius_mono _ _ one two (num 20) (num 40) Common.one_le_two h40
      (le_of_eq_add (d := zero) (by ipra_ring)) nh
  exact bounded_radius_mono_same h40 (le_of_eq_add (d := zero) (by ipra_ring))
    (norm_from_distance_same h40 d40 mr)

/-! ### The caps about a point with `|x| ≤ anchor J − 19/40` -/

/-- `16·(8·A − 3)·10 + 128 ≤ (128·A − 2)·10`. -/
theorem fit_nonprincipal_wide (J : PTm n) :
    Γ ⊢[PRAAx] le (num 16*monus (num 8*anchor J) (num 3)*num 10+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator J*num 10) := by
  have hA := anchor_positive (Γ := Γ) J
  have p7 : Γ ⊢[PRAAx] pw two (num 7) ≐ num 128 := pw_numeral 2 7
  have e7 := natEq p7
  have h2 : Γ ⊢[PRAAx] le two (pw two (num 7)*anchor J) := by
    ipra_le 128 * sl hA + 126 with 𝔞 (anchor J) * e7
  have eI := natEq (eq_add_of_le h2)
  have eg := natEq (eq_add_of_le (three_le_eight_anchor (Γ := Γ) J))
  unfold RetainedTaylorDegreeBudget.innerNumerator RetainedTaylorDegreeBudget.blockSize
  ipra_le 332 with 10 * 𝔞 (anchor J) * e7 + 160 * eg - 10 * eI

/-- A point with `|x| ≤ (40·A − 19)/40` lies in the disk `|x| ≤ 16·(8·A − 3)/128`. -/
theorem wide_inner (J x : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 40*anchor J) (num 39)+num 20) (num 40)) :
    Γ ⊢[PRAAx] bounded x (num 16*monus (num 8*anchor J) (num 3)) (num 128) := by
  have fit := margin_fit (Γ := Γ) J
  unfold PrincipalRightUniformDerivative.innerNumerator at fit
  exact bounded_radius_mono x _ (num 40) _ (num 128) (Common.one_le_succ (num 39))
    (Common.one_le_succ (num 127)) (by ipra_le 16 * sl fit + 512) hx

/-- **The caps of the tables of all characters on the disk of radius `1/10` about a point with
`|x| ≤ anchor J − 19/40`.** -/
theorem wide_caps (q J k kp x : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 40*anchor J) (num 39)+num 20) (num 40)) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one (num 10) (charCap q J) :=
  character_caps_wide q J k kp x (num 16*monus (num 8*anchor J) (num 3))
    (monus (num 40*anchor J) (num 39)+num 20) (num 40) (num 10)
    (monus (num 40*anchor J) (num 39)+num 24) hq (Common.one_le_succ (num 39))
    (Common.one_le_succ (num 9)) (wide_inner J x hx) (fit_nonprincipal_wide J) hx
    (le_of_eq_add (d := zero) (by ipra_ring)) (margin_fit J)

/-- **The caps of the tables of all characters about a node with `1/2 ≤ Re s ≤ 1`**, on the disk
of radius `1/10`. -/
theorem node_caps (q J k kp S H j u : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u))) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) (chartPoint (vertexCenter J S H j) u) one (num 10) (charCap q J) :=
  wide_caps q J k kp _ hq (node_position J S H j u hS hH hj hu hhalf hab)

#print axioms principal_centre_cap
#print axioms character_caps_wide
#print axioms node_position
#print axioms wide_caps
#print axioms node_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginCaps
