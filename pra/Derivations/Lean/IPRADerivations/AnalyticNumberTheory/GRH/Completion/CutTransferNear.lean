import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalMarkedCut

/-!
# A point close to a root in a rectangle lies in the enlarged rectangle

Coordinates. A Gaussian rational `ρ` in the chart anchored at `J` (the point `s = ρ + anchor J`)
has the raw denominator `D = rawDen ρ` and the cleared parts `P = realPositive J ρ`,
`N = realNegative ρ`, `P' = imagPositive ρ`, `N' = imagNegative ρ`:
`Re s = (P − N)/D`, `Im s = (P' − N')/D`. A node `centered J x d p m` has `Re s = x/d`,
`Im s = (p − m)/d`; a canonical root strictly inside a rectangle is such a node with
`x = rootAbscissa J r`, `d = rawDen r`, `p = imagPositive r`, `m = imagNegative r`
(`RetainedInteriorKernelCoordinates.centered_root_coordinates`).

## Results

* `near_real`, `near_imag`: if `|node − ρ| ≤ a/G` then the real parts and the imaginary parts
  differ by at most `a/G`, in cleared form
  `G·(D·x + d·N) ≤ G·d·P + a·d·D`, `G·d·P ≤ G·(D·x + d·N) + a·d·D` and the same for
  `D·p + d·N'` against `D·m + d·P'`. (The contrapositives of `TubeMarksNodes.real_distance`,
  `TubeMarksNodes.height_distance`: no rounding is lost.)
* `near_root_region`: a node `r` with `X/S < Re r < 2`, `|Im r| < U/S` and
  `Re r > 1/2 + 1/(16T)`, and a point `ρ` with `|r − ρ| ≤ a/G`: then
  `X/S − a/G ≤ Re ρ ≤ 2 + a/G`, `|Im ρ| ≤ U/S + a/G` and `Re ρ > 1/2 + 1/(16T) − a/G`,
  the five cleared inequalities that `CutTransferCut.highCut` reads.
* `interior_coordinates`: the four inequalities of a strictly interior root in the abscissa form.
* `interior_root_position`: a canonical root in the closed rectangle (crossing bit one) and
  strictly inside it, with `S ≤ 4X` and `U ≤ S(J+1)`, has `|r| ≤ anchor J` in the chart.

Not proved here: nothing about a split or a table; all terms are arbitrary.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferNear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (canonical canonical_pair canonical_unique)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalReciprocal (bound_congr)
open RationalNormalForm (normalize_well_formed)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorKernelCoordinates (rootAbscissa coordinate_bounds)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalMarkedCut (grid_root_represents real_vertex_upper)
open RetainedRectangleRootSelection (crossingBit)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedRightCrossingSeparation (rightVertexRow right_vertex_row_le)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents centered_vertex_inner_disk)
open PrincipalTaylorCommonCutoff (report_integral_radius)
open ContourCountContradiction (lower_bounded_absurd)
open TubeMarksSearch (apart)
open TubeMarksNodes (real_distance height_distance)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A bound of the distance bounds each coordinate -/

/-- If cleared coordinates `u`, `v` over the denominator `K` that differ by `c` force the distance
`≥ (a·K + 1)/(G·K)` whenever `a·K + 1 ≤ G·c`, then a distance `≤ a/G` forces
`G·|u − v| ≤ a·K`. -/
private theorem within_of_bounded (z u v K a G : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hG : Γ ⊢[PRAAx] le one G)
    (far₁ : Γ ⊢[PRAAx] apart u v (monus u v) ⟶ le ((a*K+one)*K) ((G*K)*monus u v) ⟶
      lower z (a*K+one) (G*K))
    (far₂ : Γ ⊢[PRAAx] apart u v (monus v u) ⟶ le ((a*K+one)*K) ((G*K)*monus v u) ⟶
      lower z (a*K+one) (G*K))
    (near : Γ ⊢[PRAAx] bounded z a G) :
    Γ ⊢[PRAAx] le (G*u) (G*v+a*K) ⋏ le (G*v) (G*u+a*K) := by
  have hGK : Γ ⊢[PRAAx] le one (G*K) := Common.one_le_mul _ _ hG hK
  have gap : Γ ⊢[PRAAx] lt (a*(G*K)) ((a*K+one)*G) := by ipra_le! with [hG]
  refine .andI ?_ ?_
  · refine (lt_or_le (G*v+a*K) (G*u)).orE ?_ Prf.hyp0
    refine (le_total v u).orE ?_ ?_
    · have big : le v u :: lt (G*v+a*K) (G*u) :: Γ ⊢[PRAAx] lt (G*v+a*K) (G*u) := Prf.hyp1
      have e : le v u :: lt (G*v+a*K) (G*u) :: Γ ⊢[PRAAx] u ≐ v+monus u v :=
        eq_add_of_le Prf.hyp0
      have far : le v u :: lt (G*v+a*K) (G*u) :: Γ ⊢[PRAAx] apart u v (monus u v) :=
        .orI₂ (le_congr (.eqRefl _) e.eqSymm (le_refl _))
      have scaled := le_congr (.eqRefl _) (congrMul (.eqRefl G) e) (le_of_lt big)
      have hc : le v u :: lt (G*v+a*K) (G*u) :: Γ ⊢[PRAAx]
          le ((a*K+one)*K) ((G*K)*monus u v) := by
        have s := le_congr (.eqRefl _) (congrMul (.eqRefl G) e) big
        have t := mul_le_mul_left K s
        exact le_of_add_le_add_right (c := K*(G*v))
          (le_congr (by ipra_ring) (by ipra_ring) t)
      exact lower_bounded_absurd z (a*K+one) (G*K) a G _ hGK.wk.wk hG.wk.wk
        ((far₁.wk.wk.impE far).impE hc) near.wk.wk gap.wk.wk
    · exact le_lt_absurd _ (le_trans (mul_le_mul_left G Prf.hyp0) (le_add_right _ _)) Prf.hyp1
  · refine (lt_or_le (G*u+a*K) (G*v)).orE ?_ Prf.hyp0
    refine (le_total u v).orE ?_ ?_
    · have big : le u v :: lt (G*u+a*K) (G*v) :: Γ ⊢[PRAAx] lt (G*u+a*K) (G*v) := Prf.hyp1
      have e : le u v :: lt (G*u+a*K) (G*v) :: Γ ⊢[PRAAx] v ≐ u+monus v u :=
        eq_add_of_le Prf.hyp0
      have far : le u v :: lt (G*u+a*K) (G*v) :: Γ ⊢[PRAAx] apart u v (monus v u) :=
        .orI₁ (le_congr (.eqRefl _) e.eqSymm (le_refl _))
      have hc : le u v :: lt (G*u+a*K) (G*v) :: Γ ⊢[PRAAx]
          le ((a*K+one)*K) ((G*K)*monus v u) := by
        have s := le_congr (.eqRefl _) (congrMul (.eqRefl G) e) big
        have t := mul_le_mul_left K s
        exact le_of_add_le_add_right (c := K*(G*u))
          (le_congr (by ipra_ring) (by ipra_ring) t)
      exact lower_bounded_absurd z (a*K+one) (G*K) a G _ hGK.wk.wk hG.wk.wk
        ((far₂.wk.wk.impE far).impE hc) near.wk.wk gap.wk.wk
    · exact le_lt_absurd _ (le_trans (mul_le_mul_left G Prf.hyp0) (le_add_right _ _)) Prf.hyp1

/-- **Real parts within the distance.** `|Re node − Re ρ| ≤ a/G`, cleared. -/
theorem near_real (J x d p m ρ a G : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hG : Γ ⊢[PRAAx] le one G)
    (near : Γ ⊢[PRAAx] bounded (qsub (centered J x d p m) ρ) a G) :
    Γ ⊢[PRAAx] le (G*(rawDen ρ*x+d*realNegative ρ)) (G*(d*realPositive J ρ)+a*(d*rawDen ρ)) ⋏
      le (G*(d*realPositive J ρ)) (G*(rawDen ρ*x+d*realNegative ρ)+a*(d*rawDen ρ)) := by
  have hK : Γ ⊢[PRAAx] le one (d*rawDen ρ) := Common.one_le_mul _ _ hd (raw_den_positive ρ)
  have hGK : Γ ⊢[PRAAx] le one (G*(d*rawDen ρ)) := Common.one_le_mul _ _ hG hK
  exact within_of_bounded _ _ _ (d*rawDen ρ) a G hK hG
    (.impI (.impI (real_distance J x d p m ρ _ _ _ hd.wk.wk hGK.wk.wk Prf.hyp1 Prf.hyp0)))
    (.impI (.impI (real_distance J x d p m ρ _ _ _ hd.wk.wk hGK.wk.wk Prf.hyp1 Prf.hyp0))) near

/-- **Imaginary parts within the distance.** `|Im node − Im ρ| ≤ a/G`, cleared. -/
theorem near_imag (J x d p m ρ a G : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hG : Γ ⊢[PRAAx] le one G)
    (near : Γ ⊢[PRAAx] bounded (qsub (centered J x d p m) ρ) a G) :
    Γ ⊢[PRAAx] le (G*(rawDen ρ*p+d*imagNegative ρ)) (G*(rawDen ρ*m+d*imagPositive ρ)+a*(d*rawDen ρ)) ⋏
      le (G*(rawDen ρ*m+d*imagPositive ρ)) (G*(rawDen ρ*p+d*imagNegative ρ)+a*(d*rawDen ρ)) := by
  have hK : Γ ⊢[PRAAx] le one (d*rawDen ρ) := Common.one_le_mul _ _ hd (raw_den_positive ρ)
  have hGK : Γ ⊢[PRAAx] le one (G*(d*rawDen ρ)) := Common.one_le_mul _ _ hG hK
  exact within_of_bounded _ _ _ (d*rawDen ρ) a G hK hG
    (.impI (.impI (height_distance J x d p m ρ _ _ _ hd.wk.wk hGK.wk.wk Prf.hyp1 Prf.hyp0)))
    (.impI (.impI (height_distance J x d p m ρ _ _ _ hd.wk.wk hGK.wk.wk Prf.hyp1 Prf.hyp0))) near

/-! ### The enlarged rectangle -/

/-- **A point close to a node right of the cut inside the rectangle.** With `D = rawDen ρ`,
`P = realPositive J ρ`, `N = realNegative ρ`, `P' = imagPositive ρ`, `N' = imagNegative ρ`:

* `G·(X·D + S·N) ≤ S·(G·P + a·D)`             (`Re ρ ≥ X/S − a/G`),
* `G·P ≤ G·(2D + N) + a·D`                    (`Re ρ ≤ 2 + a/G`),
* `G·S·P' ≤ G·(U·D + S·N') + S·a·D`           (`Im ρ ≤ U/S + a/G`),
* `G·S·N' ≤ G·(U·D + S·P') + S·a·D`           (`Im ρ ≥ −U/S − a/G`),
* `(8T+1)·G·D + 16T·G·N < 16T·(G·P + a·D)`    (`Re ρ > 1/2 + 1/(16T) − a/G`). -/
theorem near_root_region (J T S X U x d p m ρ a G : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hG : Γ ⊢[PRAAx] le one G)
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*d) ((num 16*T)*x))
    (left : Γ ⊢[PRAAx] lt (X*d) (S*x)) (right : Γ ⊢[PRAAx] lt x (two*d))
    (low : Γ ⊢[PRAAx] lt (S*m) (U*d+S*p)) (high : Γ ⊢[PRAAx] lt (S*p) (U*d+S*m))
    (near : Γ ⊢[PRAAx] bounded (qsub (centered J x d p m) ρ) a G) :
    Γ ⊢[PRAAx] le (G*(X*rawDen ρ+S*realNegative ρ)) (S*(G*realPositive J ρ+a*rawDen ρ)) ⋏
      (le (G*realPositive J ρ) (G*(two*rawDen ρ+realNegative ρ)+a*rawDen ρ) ⋏
      (le (G*(S*imagPositive ρ)) (G*(U*rawDen ρ+S*imagNegative ρ)+S*(a*rawDen ρ)) ⋏
      (le (G*(S*imagNegative ρ)) (G*(U*rawDen ρ+S*imagPositive ρ)+S*(a*rawDen ρ)) ⋏
      lt ((num 8*T+one)*(G*rawDen ρ)+(num 16*T)*(G*realNegative ρ))
        ((num 16*T)*(G*realPositive J ρ+a*rawDen ρ))))) := by
  let D := rawDen ρ
  let P := realPositive J ρ
  let N := realNegative ρ
  let P' := imagPositive ρ
  let N' := imagNegative ρ
  have re := near_real J x d p m ρ a G hd hG near
  have im := near_imag J x d p m ρ a G hd hG near
  have r₁ : Γ ⊢[PRAAx] le (G*(D*x+d*N)) (G*(d*P)+a*(d*D)) := re.andE₁
  have r₂ : Γ ⊢[PRAAx] le (G*(d*P)) (G*(D*x+d*N)+a*(d*D)) := re.andE₂
  have i₁ : Γ ⊢[PRAAx] le (G*(D*p+d*N')) (G*(D*m+d*P')+a*(d*D)) := im.andE₁
  have i₂ : Γ ⊢[PRAAx] le (G*(D*m+d*P')) (G*(D*p+d*N')+a*(d*D)) := im.andE₂
  have hGD : Γ ⊢[PRAAx] le one (G*D) := Common.one_le_mul _ _ hG (raw_den_positive ρ)
  have c₁ : Γ ⊢[PRAAx] le (G*(X*D+S*N)) (S*(G*P+a*D)) := by
    refine Common.mul_cancel_le hd ?_
    have a₁ := mul_le_mul_left (G*D) (le_of_lt left)
    have a₂ := mul_le_mul_left S r₁
    have m₁ : Γ ⊢[PRAAx] le (d*(G*(X*D+S*N))) (S*(G*(D*x+d*N))) :=
      le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (S*(G*(d*N))) a₁)
    have m₂ : Γ ⊢[PRAAx] le (S*(G*(D*x+d*N))) (d*(S*(G*P+a*D))) :=
      le_congr (.eqRefl _) (by ipra_ring) a₂
    exact le_trans m₁ m₂
  have c₂ : Γ ⊢[PRAAx] le (G*P) (G*(two*D+N)+a*D) := by
    refine Common.mul_cancel_le hd ?_
    have a₁ := mul_le_mul_left (G*D) (le_of_lt right)
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) r₂)
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (G*(d*N)+a*(d*D)) a₁))
  have c₃ : Γ ⊢[PRAAx] le (G*(S*P')) (G*(U*D+S*N')+S*(a*D)) := by
    refine Common.mul_cancel_le hd ?_
    have a₁ := mul_le_mul_left (G*D) (le_of_lt high)
    have a₂ := mul_le_mul_left S i₂
    have m₁ : Γ ⊢[PRAAx] le (d*(G*(S*P'))+S*(G*(D*m))) (S*(G*(D*p+d*N')+a*(d*D))) :=
      le_congr (by ipra_ring) (.eqRefl _) a₂
    have m₂ : Γ ⊢[PRAAx] le (S*(G*(D*p+d*N')+a*(d*D)))
        (d*(G*(U*D+S*N')+S*(a*D))+S*(G*(D*m))) :=
      le_congr (by ipra_ring) (by ipra_ring)
        (add_le_add_right (S*(G*(d*N'))+S*(a*(d*D))) a₁)
    exact le_of_add_le_add_right (c := S*(G*(D*m))) (le_trans m₁ m₂)
  have c₄ : Γ ⊢[PRAAx] le (G*(S*N')) (G*(U*D+S*P')+S*(a*D)) := by
    refine Common.mul_cancel_le hd ?_
    have a₁ := mul_le_mul_left (G*D) (le_of_lt low)
    have a₂ := mul_le_mul_left S i₁
    have m₁ : Γ ⊢[PRAAx] le (d*(G*(S*N'))+S*(G*(D*p))) (S*(G*(D*m+d*P')+a*(d*D))) :=
      le_congr (by ipra_ring) (.eqRefl _) a₂
    have m₂ : Γ ⊢[PRAAx] le (S*(G*(D*m+d*P')+a*(d*D)))
        (d*(G*(U*D+S*P')+S*(a*D))+S*(G*(D*p))) :=
      le_congr (by ipra_ring) (by ipra_ring)
        (add_le_add_right (S*(G*(d*P'))+S*(a*(d*D))) a₁)
    exact le_of_add_le_add_right (c := S*(G*(D*p))) (le_trans m₁ m₂)
  have c₅ : Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*D)+(num 16*T)*(G*N)) ((num 16*T)*(G*P+a*D)) := by
    let fails : Fm PTm n := le ((num 16*T)*(G*P+a*D)) ((num 8*T+one)*(G*D)+(num 16*T)*(G*N))
    refine (lt_or_le ((num 8*T+one)*(G*D)+(num 16*T)*(G*N)) ((num 16*T)*(G*P+a*D))).orE Prf.hyp0 ?_
    have a₁ := Order.mul_lt_mul_left hGD cut
    have a₂ := mul_le_mul_left (num 16*T) r₁
    have a₃ : fails :: Γ ⊢[PRAAx] le (d*((num 16*T)*(G*P+a*D)))
        (d*((num 8*T+one)*(G*D)+(num 16*T)*(G*N))) := mul_le_mul_left d Prf.hyp0
    have m₁ : fails :: Γ ⊢[PRAAx] le ((G*D)*((num 16*T)*x)+(num 16*T)*(G*(d*N)))
        (d*((num 16*T)*(G*P+a*D))) :=
      le_congr (by ipra_ring) (by ipra_ring) a₂.wk
    have m₂ : fails :: Γ ⊢[PRAAx] le (d*((num 16*T)*(G*P+a*D)))
        ((G*D)*((num 8*T+one)*d)+(num 16*T)*(G*(d*N))) :=
      le_congr (.eqRefl _) (by ipra_ring) a₃
    exact le_lt_absurd _ (le_of_add_le_add_right (le_trans m₁ m₂)) a₁.wk
  exact .andI c₁ (.andI c₂ (.andI c₃ (.andI c₄ c₅)))

/-! ### A root strictly inside a rectangle -/

/-- The four strict inequalities of an interior root, in the abscissa `x = rootAbscissa J r`:
`X·d < S·x`, `x < 2d`, `S·m < U·d + S·p`, `S·p < U·d + S·m`. -/
theorem interior_coordinates (J S X U r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) :
    Γ ⊢[PRAAx] lt (X*rawDen r) (S*rootAbscissa J r) ⋏
      (lt (rootAbscissa J r) (two*rawDen r) ⋏
      (lt (S*imagNegative r) (U*rawDen r+S*imagPositive r) ⋏
        lt (S*imagPositive r) (U*rawDen r+S*imagNegative r))) := by
  have order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans (le_add_left _ _) (le_of_lt hi.andE₁))
  have e : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r+rootAbscissa J r := eq_add_of_le order
  have first : Γ ⊢[PRAAx] lt (X*rawDen r) (S*rootAbscissa J r) :=
    le_of_add_le_add_right (c := S*realNegative r)
      (le_congr (by ipra_ring)
        ((congrMul (.eqRefl S) e).eqTrans (by ipra_ring)) hi.andE₁)
  exact .andI first (.andI (real_vertex_upper J S X U r hS hi)
    (.andI hi.andE₂.andE₂.andE₁ hi.andE₂.andE₂.andE₂))

/-- **The position of a root in the rectangle.** `|r| ≤ anchor J` in the chart, for a canonical
root with crossing bit one that is strictly inside the rectangle, `S ≤ 4X`, `U ≤ S(J+1)`. -/
theorem interior_root_position (J S X U r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hc : Γ ⊢[PRAAx] canonical r) (hit : Γ ⊢[PRAAx] crossingBit J S X U r ≐ one)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) :
    Γ ⊢[PRAAx] bounded r (anchor J) one := by
  let H := J+num 8
  let d := rawDen r
  let x := rootAbscissa J r
  let v := rightVertexRow H r
  let w := centeredVertex J d H x v
  have hd := raw_den_positive (Γ := Γ) r
  have wide : Γ ⊢[PRAAx] le U (S*H) := le_trans hU
    (mul_le_mul_left S (le_congr (succ_eq_add_one J).eqSymm (.eqRefl _)
      (add_le_add_left J (Common.one_le_succ (num 7)))))
  have rowAtRoot := right_vertex_row_le J S X U H r hS wide hit
  have repr := grid_root_represents J S X U H r hS wide hi hc
  have canon : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hd) (normalize_well_formed _ _ hd)
  have read := canonical_unique w r (vertexNumerator J d H x v) d canon hc hd
    (centered_vertex_represents J d H x v hd) repr
  have bounds := coordinate_bounds J S X U H r hS hX wide hi
  have lowerX : Γ ⊢[PRAAx] le d (num 32*x) :=
    le_trans bounds.andE₁ (by ipra_le 28*sl (zero_le x))
  have upperX : Γ ⊢[PRAAx] le x (num 4*d) :=
    le_trans bounds.andE₂.andE₁ (by ipra_le 2*sl (zero_le d))
  have top : Γ ⊢[PRAAx] le v (two*(H*d)) :=
    le_congr (.eqRefl _) (by ipra_ring) rowAtRoot
  have inner := centered_vertex_inner_disk J d H x v hd lowerX upperX top (le_refl H)
  exact bound_congr read (.eqRefl _) (.eqRefl _)
    (report_integral_radius J w (equivalent_inner_radius J w inner))

#print axioms near_real
#print axioms near_imag
#print axioms near_root_region
#print axioms interior_coordinates
#print axioms interior_root_position

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferNear
