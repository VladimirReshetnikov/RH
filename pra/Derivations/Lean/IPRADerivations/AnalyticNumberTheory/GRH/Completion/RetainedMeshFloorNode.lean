import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedMeshFloorLipschitz

/-!
# The retained floor at the selected roots from a floor at the nodes of a finite mesh

Fix a modulus `q ≥ 1`, a retained ordinal `b < count q`, an anchor `J`, a stage `t`, a grid
denominator `S ≥ 1`, a height `H ≤ J + 8`, a row `j ≤ 2HS`, a chart coordinate `w` and a
separation denominator `B ≥ 1`. Let `c = vertexCenter J S H j`, `C = splitSource q b J t` the
scheduled Taylor table of the `b`-th retained packet at stage `t + 1`, `T(z)` its Horner value
(the value `entry (values q J (t+1) z) (b+1)` the report stores, `stored_value`), `R` the selected
roots of the counted reference (chart radius `≤ 14/15`), and `D = 2^{t+1}`.

The mesh. `M = meshSize q J t = mesh q J (t+1) D = 16 · D · (lip q J (t+1) + 1)`, with the Lipschitz
constant `lip` of `RetainedMeshFloorLipschitz`. The nodes are the `(2M+1)²` points
`u_i = entry (grid 1 M) i`, `i < (2M+1)²`, of the square grid of spacing `1/M` on `[-1,1]²`
(`GaussianRationalSquareGrid.grid`). The two inequalities of `mesh_paid` are `M ≥ 15` and
`2 · lip · D ≤ M`, i.e. the Lipschitz slack `2 lip / M` is at most `1/D`.

* `meshFloor q b J t c w B` (an object formula, a bounded quantifier over the node index): for
  every `i < (2M+1)²` with `|u_i| ≤ 1` and `|w − u_i| ≤ (M+B)/(BM)` (= `1/B + 1/M`),

    `|T(c + (15/8) u_i)| ≥ 3/D = 3 · 2^{-(t+1)}`.

  It is the principal certificate `CountedDiskPrincipalClearanceGrid.certificate` instantiated at
  the retained table, the chart of the vertex, the mesh `M` and the denominator `D`; its truth value
  is the primitive recursive bit `meshBit` (`mesh_floor_of_bit`, from bounded reflection).

Proved:

* `stored_floor_at`: `meshFloor`, `|r| ≤ 14/15` and `|w − r| ≤ 1/B` give `|T(c + (15/8) r)| ≥ 2/D`.
  The node `u` nearest to `r` has `|u − r| ≤ 1/M`, `|u| ≤ 1` and `|w − u| ≤ 1/B + 1/M`
  (`CountedDiskPrincipalClearanceGrid.covered`), so the floor `3/D` holds at `u`; the Lipschitz
  bound `RetainedMeshFloorLipschitz.chart_lipschitz` moves it to `r` at the cost `2 lip/M ≤ 1/D`.
* `root_floor_of_mesh`: `meshFloor` gives `RetainedSourceClearanceGuard.rootFloor`, the floor
  `2 · 2^{-(t+1)}` at every selected root within `1/B` of `w`.

Slack. The node floor `3/D` exceeds the floor `2/D` needed at the roots by exactly the Lipschitz
allowance `1/D`, which the mesh size pays.

Nothing is assumed beyond the hypotheses listed in each signature; the mesh floor itself is a
hypothesis (`hfloor`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMeshFloorNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskPrincipalClearanceGrid (certificate certificateBit certificate_bit certificate_at covered
  mesh mesh_paid subst_certificate subst_mesh)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono subst_unit)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (canonical)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSquareGrid (grid nearestIndex)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values)
open RetainedCountedMarginBoundary (subst_vertexCenter subst_splitSource)
open RetainedCountedMarginReference (splitSource selectedRoots selected_root_radii)
open RetainedMeshFloorLipschitz (stored_value chart_lipschitz)
open RetainedSourceClearanceGuard (rootFloor subst_selectedRoots)
open RetainedSourceClearancePoint (floorAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The mesh denominator: `16 · 2^{t+1} · (lip q J (t+1) + 1)`. -/
def meshSize (q J t : PTm n) : PTm n := mesh q J (succ t) (unit (succ t))

/-- **Floor at the nodes of the mesh.** For every node `u_i` of the grid of spacing `1/M`
(`M = meshSize q J t`) with `|u_i| ≤ 1` and `|w − u_i| ≤ (M+B)/(BM)`:
`|T(c + (15/8) u_i)| ≥ 3 · 2^{-(t+1)}`, `T` the scheduled table of the `b`-th retained packet at
stage `t + 1`. -/
def meshFloor (q b J t c w B : PTm n) : Fm PTm n :=
  certificate (splitSource q b J t) c w (meshSize q J t) B (unit (succ t))

/-- The primitive recursive truth value of `meshFloor`. -/
def meshBit (q b J t c w B : PTm n) : PTm n :=
  certificateBit (splitSource q b J t) c w (meshSize q J t) B (unit (succ t))

ipra_subst meshSize [subst_mesh, subst_unit, PTm.subst_succ]
ipra_subst meshFloor [subst_certificate, subst_splitSource, subst_meshSize, subst_unit, PTm.subst_succ]

/-- The mesh floor is decided by its bit. -/
theorem mesh_floor_of_bit (q b J t c w B : PTm n)
    (h : Γ ⊢[PRAAx] meshBit q b J t c w B ≐ one) : Γ ⊢[PRAAx] meshFloor q b J t c w B :=
  (certificate_bit _ _ _ _ _ _).iffMp h

/-- **Floor at a point of radius `≤ 14/15` near `w` from the mesh floor.** -/
theorem stored_floor_at (q b J t S H j w B r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] bounded r (num 14) (num 15))
    (hnear : Γ ⊢[PRAAx] distanceBounded w r one B)
    (hfloor : Γ ⊢[PRAAx] meshFloor q b J t (vertexCenter J S H j) w B) :
    Γ ⊢[PRAAx] lower (entry (values q J (succ t) (chartPoint (vertexCenter J S H j) r)) (succ b))
      two (unit (succ t)) := by
  let c := vertexCenter J S H j
  let D := unit (succ t)
  let M := meshSize q J t
  let i := nearestIndex one M r
  let u := entry (grid one M) i
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hm := mesh_paid q J (succ t) D hD
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ (num 14)) hm.andE₁
  have hit := covered M B w r hm.andE₁ hB hr hnear
  have Hr : Γ ⊢[PRAAx] bounded r one one :=
    bounded_radius_mono r _ _ _ _ (Common.one_le_succ (num 14)) (le_refl one) (by ipra_le 1) hr
  have diff := chart_lipschitz q b J t S H j u r M hq hb hS hH hj hit.andE₂.andE₁ Hr hM
    (distance_symmetric _ _ _ _ hM hit.andE₂.andE₂.andE₂)
  have fit : Γ ⊢[PRAAx] distanceBounded (entry (values q J (succ t) (chartPoint c u)) (succ b))
      (entry (values q J (succ t) (chartPoint c r)) (succ b)) one D :=
    distance_radius_mono _ _ _ _ _ _ hM hD (le_congr (.eqRefl _) (one_mul _).eqSymm hm.andE₂) diff
  have start := certificate_at (splitSource q b J t) c w M B D i hfloor hit.andE₁ hit.andE₂.andE₁
    hit.andE₂.andE₂.andE₁
  have start' : Γ ⊢[PRAAx] lower (entry (values q J (succ t) (chartPoint c u)) (succ b)) (num 3) D :=
    lower_congr (stored_value q b J t (chartPoint c u) hb) (.eqRefl _) (.eqRefl _) start
  exact lower_after_error _ _ two one D (le_refl one) hD
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) start') fit

private theorem shift_count (q : PTm n) : Syn.shift (count q) = count (Syn.shift q) := by
  simp only [Syn.shift, GeneratedExponentTables.subst_count]

private theorem shift_height (J : PTm n) : Syn.shift (J+num 8) = Syn.shift J+num 8 := by
  simp only [Syn.shift, PTm.subst_add, PTm.subst_num]

private theorem shift_rowBound (H S : PTm n) :
    Syn.shift (two*(H*S)) = two*(Syn.shift H*Syn.shift S) := by
  simp only [Syn.shift, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, two, one]

private theorem shift_vertexCenter (J S H j : PTm n) :
    Syn.shift (vertexCenter J S H j) =
      vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j) := by
  simp only [Syn.shift, subst_vertexCenter]

private theorem shift_selectedRoots (q b J t c : PTm n) :
    Syn.shift (selectedRoots q b J t c) =
      selectedRoots (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift c) := by
  simp only [Syn.shift, subst_selectedRoots]

/-- **The floor at the selected roots from the mesh floor.** -/
theorem root_floor_of_mesh (q b J t S H j w B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hB : Γ ⊢[PRAAx] le one B)
    (hfloor : Γ ⊢[PRAAx] meshFloor q b J t (vertexCenter J S H j) w B) :
    Γ ⊢[PRAAx] rootFloor q b J t (vertexCenter J S H j) w B := by
  refine .allI (.impI ?_)
  let Δ : List (Fm PTm (n+1)) :=
    lt (var 0) (Syn.shift (length (selectedRoots q b J t (vertexCenter J S H j)))) :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx]
      lt (var 0) (Syn.shift (length (selectedRoots q b J t (vertexCenter J S H j)))) := Prf.hyp0
  have q' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have b' : Δ ⊢[PRAAx] lt (Syn.shift b) (count (Syn.shift q)) := shift_count q ▸ (Order.shift_lt hb).wk
  have S' : Δ ⊢[PRAAx] le one (Syn.shift S) := (Order.shift_one_le hS).wk
  have H' : Δ ⊢[PRAAx] le (Syn.shift H) (Syn.shift J+num 8) := shift_height J ▸ (Order.shift_le hH).wk
  have j' : Δ ⊢[PRAAx] le (Syn.shift j) (two*(Syn.shift H*Syn.shift S)) :=
    shift_rowBound H S ▸ (Order.shift_le hj).wk
  have B' : Δ ⊢[PRAAx] le one (Syn.shift B) := (Order.shift_one_le hB).wk
  have fl0 : Γ.map Fm.shift ⊢[PRAAx] meshFloor (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t)
      (vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j)) (Syn.shift w) (Syn.shift B) := by
    simpa only [Fm.shift, Syn.shift, subst_meshFloor, subst_vertexCenter] using hfloor.shift
  have fl : Δ ⊢[PRAAx] meshFloor (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t)
      (vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j)) (Syn.shift w) (Syn.shift B) :=
    fl0.wk
  have hroot : Δ ⊢[PRAAx]
      canonical (entry (Syn.shift (selectedRoots q b J t (vertexCenter J S H j))) (var 0)) ⋏
        bounded (entry (Syn.shift (selectedRoots q b J t (vertexCenter J S H j))) (var 0))
          (num 14) (num 15) :=
    (selected_root_radii (Γ := Γ) q b J t (vertexCenter J S H j)).allOpen.wk.impE hk
  show Δ ⊢[PRAAx] floorAt (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t)
    (Syn.shift (vertexCenter J S H j)) (Syn.shift w) (Syn.shift B)
    (entry (Syn.shift (selectedRoots q b J t (vertexCenter J S H j))) (var 0))
  rw [shift_selectedRoots, shift_vertexCenter] at hroot ⊢
  let r := entry (selectedRoots (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t)
    (vertexCenter (Syn.shift J) (Syn.shift S) (Syn.shift H) (Syn.shift j))) (var 0)
  let near := canonical r ⋏ distanceBounded (Syn.shift w) r one (Syn.shift B)
  refine .impI ?_
  have hn : (near :: Δ) ⊢[PRAAx] near := Prf.hyp0
  exact stored_floor_at (Syn.shift q) (Syn.shift b) (Syn.shift J) (Syn.shift t) (Syn.shift S)
    (Syn.shift H) (Syn.shift j) (Syn.shift w) (Syn.shift B) r q'.wk b'.wk S'.wk H'.wk j'.wk B'.wk
    hroot.andE₂.wk hn.andE₂ fl.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMeshFloorNode
