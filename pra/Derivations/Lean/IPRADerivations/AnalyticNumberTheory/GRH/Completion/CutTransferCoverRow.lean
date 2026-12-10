import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferNear
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalNormalizedRoots
import IPRADerivations.Core.Division

/-!
# A point right of the cut lies in the chart of a mesh row

The counted margin (`CutTransferCounted.counted_table_lower`) is stated at a point
`chartPoint c w = c + (15/8)·w` of the chart centred at `c = vertexCenter J V H j`, the point of
real part two on the ordinate of the row `j` of a mesh of denominator `V`, for a canonical `w` with
`|w| ≤ 4/5`. This module produces the row and the chart coordinate for a given point.

Notation. A point `z` of the chart anchored at `J` (the point `s = z + anchor J`) is given on its own
mesh: denominator `d`, column `x`, row `v`, i.e. `Re s = x/d`, `Im s = v/d − H`
(`represents z (vertexNumerator J d H x v) d`). For a mesh denominator `V`:

* `coverRow V d v = ⌊v·V/d⌋`, the row of the mesh of `V` at or below the ordinate of `z`;
* `coverCentre J V H d v = vertexCenter J V H (coverRow V d v)`, the centre `c`: `Re = 2`,
  `Im = coverRow/V − H`, so `0 ≤ Im s − Im c < 1/V`;
* `coverPoint J V H d v z = normalized z c = (8/15)·(z − c)`, the chart coordinate `w`.

## Results

* `row_cover`: for `1 ≤ d`, `1 ≤ V`, `1 ≤ T`, `z` canonical, `x ≤ 2d` (`Re s ≤ 2`),
  `(8T+1)·d < 16T·x` (`Re s > 1/2 + 1/(16T)`), `v ≤ 2·H·d` (`Im s ≤ H`) and

      `8·T ≤ V·V`,

  the four statements `chartPoint c w ≐ z`, `canonical w`, `|w| ≤ 4/5`, `coverRow V d v ≤ 2·H·V`.
* `root_cover`: the same for a canonical root `r` strictly inside a rectangle
  (`strictInterior J S X U r`, `1 ≤ S`, `U ≤ S·H`) that is right of the cut, with
  `d = rawDen r`, `x = rootAbscissa J r`, `v = rightVertexRow H r`.

The distance. `|s − s_c|² = (2 − Re s)² + (Im s − Im c)² < (3/2 − ε)² + 1/V²` with `ε = 1/(16T)`.
This is at most `(3/2)²` if `1/V² ≤ 3ε − ε²`, i.e. `256·T² ≤ (48·T − 1)·V²`; the hypothesis
`8·T ≤ V·V` (with `1 ≤ T`) is a sufficient form of it (`6·T ≤ V·V` would also do). The proof is the
certificate of `disk_arithmetic`.

Not proved here: nothing about a split or a table. The mesh denominator `V` and the length `T` of
the cut are arbitrary terms related only by `8·T ≤ V·V`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCoverRow

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq scale eval_re_code eval_im_code)
open CountedDiskPrincipalNormalizedRoots (normalized)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (circleRadius chartPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (canonical represents represents_rescale qmul qmul_canonical
  positive_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (qsub bounded bounded_of_cleared qsub_represents qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticDivision (qone qadd_congr rescale_to)
open GaussianRationalTravelScaling (inverse inverse_radius)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedPrincipalMarkedCut (grid_root_represents)
open RetainedRightCrossingSeparation (rightVertexRow)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open CutTransferNear (interior_coordinates)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The row, the centre and the chart coordinate -/

/-- The row of the mesh of denominator `V` at or below the ordinate `v/d`: `⌊v·V/d⌋`. -/
def coverRow (V d v : PTm n) : PTm n := quo (v*V) d

/-- The chart centre of the row `coverRow V d v`: real part two, ordinate `coverRow/V − H`. -/
def coverCentre (J V H d v : PTm n) : PTm n := vertexCenter J V H (coverRow V d v)

/-- The chart coordinate of `z` in the chart of `coverCentre`: `(8/15)·(z − c)`. -/
def coverPoint (J V H d v z : PTm n) : PTm n := normalized z (coverCentre J V H d v)

/-! ### The arithmetic of the distance -/

/-- **The distance to the centre, cleared.** With `u/d = 2 − Re s`, `e/(d·V) = Im s − Im c`:
if `u/d ≤ 3/2 − 1/(16T)` (`16T·u + d ≤ 24T·d`), `e ≤ d` and `8T ≤ V²`, then
`(u/d)² + (e/(d·V))² ≤ (3/2)²`. -/
theorem disk_arithmetic (T V d u e : PTm n)
    (hT : Γ ⊢[PRAAx] le one T)
    (hcut : Γ ⊢[PRAAx] le ((num 16*T)*u+d) ((num 24*T)*d))
    (he : Γ ⊢[PRAAx] le e d) (hV : Γ ⊢[PRAAx] le (num 8*T) (V*V)) :
    Γ ⊢[PRAAx] le ((two*two)*((u*V)*(u*V)+e*e)) ((num 3*num 3)*((d*V)*(d*V))) := by
  have hK : Γ ⊢[PRAAx] le one (num 256*(T*T)) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 255)) (Common.one_le_mul _ _ hT hT)
  refine Common.mul_cancel_le hK ?_
  ipra_le 4*𝔞 V^2*(sl hcut^2+2*(16*𝔞 T*𝔞 u)*sl hcut)+1024*𝔞 T^2*sl he*(𝔞 d+𝔞 e)+
    𝔞 d^2*(4*𝔞 V^2*sl hT+128*𝔞 T*sl hV+60*𝔞 T*𝔞 V^2)

/-! ### The covering -/

/-- **A point right of the cut in the chart of its row.** `z` is the point of column `x` and row
`v` on the mesh of denominator `d`; `V` is the mesh denominator of the chart centres. -/
theorem row_cover (J V H T x d v z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (hz : Γ ⊢[PRAAx] canonical z)
    (rep : Γ ⊢[PRAAx] represents z (vertexNumerator J d H x v) d)
    (right : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*d) ((num 16*T)*x))
    (top : Γ ⊢[PRAAx] le v (two*(H*d)))
    (mesh : Γ ⊢[PRAAx] le (num 8*T) (V*V)) :
    let c := coverCentre J V H d v
    let w := coverPoint J V H d v z
    Γ ⊢[PRAAx] (chartPoint c w ≐ z) ⋏ (canonical w ⋏ (bounded w (num 4) (num 5) ⋏
      le (coverRow V d v) (two*H*V))) := by
  intro c w
  let j := coverRow V d v
  let u := monus (two*d) x
  let e := monus (v*V) (d*j)
  let A := vertexNumerator J d H x v
  let B := vertexNumerator J V H (two*V) j
  have hd' : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le hd
  have lo : Γ ⊢[PRAAx] le (d*j) (v*V) := Division.mul_quo_le hd'
  have hi : Γ ⊢[PRAAx] lt (v*V) (d*succ j) := Division.lt_mul_succ_quo hd'
  have ee : Γ ⊢[PRAAx] v*V ≐ d*j+e := eq_add_of_le lo
  have eu : Γ ⊢[PRAAx] two*d ≐ x+u := eq_add_of_le right
  have he : Γ ⊢[PRAAx] le e d := by
    ipra_le sl (le_of_lt hi) with natEq ee
  have hcut : Γ ⊢[PRAAx] le ((num 16*T)*u+d) ((num 24*T)*d) := by
    ipra_le sl (le_of_lt cut) with 16*𝔞 T*natEq eu
  have hE : Γ ⊢[PRAAx] le one (d*V) := Common.one_le_mul _ _ hd hV
  have repz : Γ ⊢[PRAAx] represents z (scale V A) (d*V) := represents_rescale z A d V rep
  have repc : Γ ⊢[PRAAx] represents c (scale d B) (d*V) :=
    rescale_to c B V d (d*V) (centered_vertex_represents J V H (two*V) j hV) (mul_comm V d)
  have diff := qsub_represents z c (scale V A) (scale d B) (d*V) hE repz repc
  have nrm : Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub (scale V A) (scale d B)) ≐
      (u*V)*(u*V)+e*e := by
    apply deriveNat
    have eu' := natEq eu
    have ee' := natEq ee
    rw [ComplexLogarithmRemainder.normSq_eval (Γ := Γ)]
    dsimp only [A, B, vertexNumerator]
    rw [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub, GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.im_scale, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
      eval_re_code, eval_im_code, eval_re_code, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    linear_combination (𝔞 V*𝔞 u-𝔞 V*𝔞 x+2*𝔞 d*𝔞 V)*𝔞 V*eu'+(𝔞 v*𝔞 V-𝔞 d*𝔞 j+𝔞 e)*ee'
  have near : Γ ⊢[PRAAx] bounded (qsub z c) (num 3) two :=
    bounded_of_cleared _ _ (d*V) (num 3) two hE Common.one_le_two diff
      (le_congr (congrMul (.eqRefl _) nrm.eqSymm) (.eqRefl _) (disk_arithmetic T V d u e hT hcut he mesh))
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have h5 : Γ ⊢[PRAAx] le one (num 5) := Common.one_le_succ (num 4)
  have inside : Γ ⊢[PRAAx] bounded w (num 4) (num 5) := by
    have b := bounded_product (inverse (num 15) (num 8)) (qsub z c) (num 8) (num 15) (num 3) two
      h15 Common.one_le_two (radius_bounded _ _ h15) near
    have compare : Γ ⊢[PRAAx] le ((num 8*num 3)*num 5) (num 4*(num 15*two)) :=
      le_of_eq_add (d := zero) (by ipra_ring)
    exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h15 Common.one_le_two) h5 compare b
  have inv : Γ ⊢[PRAAx] qmul circleRadius (inverse (num 15) (num 8)) ≐ qone :=
    (qmul_commutative _ _).eqTrans (inverse_radius _ _ h15 (Common.one_le_succ (num 7)))
  have back : Γ ⊢[PRAAx] chartPoint c w ≐ z :=
    (qadd_congr (.eqRefl c) (GaussianRationalInvertibleNorm.qmul_roundtrip circleRadius
      (inverse (num 15) (num 8)) (qsub z c) inv (qsub_canonical z c))).eqTrans
      (GaussianRationalLinearProduct.add_sub_right c z hz)
  have row : Γ ⊢[PRAAx] le j (two*H*V) := by
    refine Common.mul_cancel_le hd (le_trans lo ?_)
    exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right V top)
  exact .andI back (.andI (qmul_canonical _ _) (.andI inside row))

/-- **A root right of the cut in the chart of its row.** `r` is canonical and strictly inside the
rectangle `X/S < Re s < 2`, `|Im s| < U/S ≤ H`, with `Re s > 1/2 + 1/(16T)`. -/
theorem root_cover (J V H T S X U r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hr : Γ ⊢[PRAAx] canonical r) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*rawDen r) ((num 16*T)*rootAbscissa J r))
    (mesh : Γ ⊢[PRAAx] le (num 8*T) (V*V)) :
    let d := rawDen r
    let v := rightVertexRow H r
    let c := coverCentre J V H d v
    let w := coverPoint J V H d v r
    Γ ⊢[PRAAx] (chartPoint c w ≐ r) ⋏ (canonical w ⋏ (bounded w (num 4) (num 5) ⋏
      le (coverRow V d v) (two*H*V))) := by
  intro d v c w
  let p := imagPositive r
  let m := imagNegative r
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have coords := interior_coordinates J S X U r hS hi
  have below : Γ ⊢[PRAAx] le m (d*H+p) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans (le_of_lt coords.andE₂.andE₂.andE₁) (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right (S*p) (mul_le_mul_right d hU))))
  have above : Γ ⊢[PRAAx] le p (d*H+m) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans (le_of_lt coords.andE₂.andE₂.andE₂) (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right (S*m) (mul_le_mul_right d hU))))
  have ev : Γ ⊢[PRAAx] d*H+p ≐ m+v := eq_add_of_le below
  have top : Γ ⊢[PRAAx] le v (two*(H*d)) := by
    ipra_le sl above with natEq ev
  exact row_cover J V H T (rootAbscissa J r) d v r hd hV hT hr
    (grid_root_represents J S X U H r hS hU hi hr) (le_of_lt coords.andE₂.andE₁) cut top mesh

#print axioms disk_arithmetic
#print axioms row_cover
#print axioms root_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCoverRow
