import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermPole

/-!
# The points of a small disk of a chart: canonicity, distance to the centre, position, separations

`UniformCapCircle.circleData` and `PrimeRemainderCauchyScaledCircle.evaluatedCircle` quantify over
the points

  `circlePoint c μ r z = qadd c (qmul μ (qmul (radiusPoint r one) z))`,   `unitCircle z`

(`unitCircle z` is `qnormSq z ≐ fraction one one`; `z` is an arbitrary term, not assumed canonical).
The transfer lemmas of the tree (`FinePositionApart.fine_between_margin`,
`TwistAuditTransfer.rows_of_pass`) want a CANONICAL point within a distance of the centre and inside
a disk of the chart. This module supplies these facts for every point `c + w` with a bounded offset
`w`, in particular for `w = μ·ζ`, `|ζ| ≤ r` (the closed disk), and for `ζ = r·z`, `|z|² = 1` (the
circle). Write `|μ| ≤ U/V`; the radius of the disk in the coordinate of the chart is `U·r/V`.

## Results (arbitrary terms, arbitrary context)

* `disk_point_canonical`: `qadd c w` is canonical. No hypothesis: `qadd` returns a pair of
  normalised rationals whatever its arguments are (`GaussianRationalHorner.qadd_canonical`). **The
  points of `circleData` are canonical for every `z`, canonical or not.**
* `offset_bounded`: `|μ·ζ| ≤ U·r/V` for `|μ| ≤ U/V`, `|ζ| ≤ r`; `circle_offset_bounded`: the same
  for `ζ = r·z`, `|z|² = 1`.
* `centre_near`, `point_near`: `|c − (c + w)| ≤ A/B` and `|(c + w) − c| ≤ A/B` for `|w| ≤ A/B` (the
  two orders that `rows_of_pass` and `fine_between_margin` ask for).
* `disk_point_position`: `|c + w| ≤ Qn/Qd` from `|c| ≤ Pn/Pd`, `|w| ≤ A/B` and
  `(Pn·B + A·Pd)·Qd ≤ Qn·(Pd·B)` (i.e. `Pn/Pd + A/B ≤ Qn/Qd`).
* `disk_point_lower`: **`|c − p| ≥ e/F` and `|w| ≤ A/B` with `A·2F ≤ e·B` (the offset is at most
  half of the separation) give `|(c + w) − p| ≥ e/(2F)`** (`ModelGermPole.pole_guard`).
* `disk_separations`, `circle_separations`: **the three separations of `circleData`** at every
  point of the closed disk, resp. of the circle: from

      `|c − r0| ≥ e₀/F₀`,   `|c − chartOne r0| ≥ e₁/F₁`,   `|c − rb| ≥ e_b/F_b`

  and the three reaches `U·r·2F₀ ≤ e₀·V`, `U·r·2F₁ ≤ e₁·V`, `U·r·2F_b ≤ e_b·V`:

      `|Z − r0| ≥ e₀/(2F₀)`,   `|Z − chartOne r0| ≥ e₁/(2F₁)`,   `|Z − rb| ≥ e_b/(2F_b)`.

The three reaches are UPPER bounds on the radius `U·r/V` of the disk: at most half of each of the
three separations of the centre. That is expected: a disk about `c` that reaches `r0`, `chartOne r0`
or `rb` contains a pole of the model.

Not proved here (explicit hypotheses): the separations of the centre (for a real mesh point
`ExplicitPartMesh.mesh_real_point`, `mesh_barrier_lower`), `|μ| ≤ U/V`, `1 ≤ V`, `1 ≤ F₀, F₁, F_b`,
the reaches, the position `|c| ≤ Pn/Pd` of the centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataPoints

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (canonical qadd qmul qadd_canonical positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right bounded_negative bounded_sum)
open WeightedContourTables (chartOne)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open ModelGermPole (pole_guard)
open UniformCapChart (circle_point)
open UniformCapCircle (circlePoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Canonicity and the offset -/

/-- **A point `c + w` is canonical**, whatever `c` and `w` are. -/
theorem disk_point_canonical (c w : PTm n) : Γ ⊢[PRAAx] canonical (qadd c w) := qadd_canonical c w

/-- `|μ·ζ| ≤ U·r/V` for `|μ| ≤ U/V`, `|ζ| ≤ r`. -/
theorem offset_bounded (μ U V r ζ : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (hζ : Γ ⊢[PRAAx] bounded ζ r one) :
    Γ ⊢[PRAAx] bounded (qmul μ ζ) (U*r) V :=
  bounded_product_one_right hV hμ hζ

/-- `|μ·(r·z)| ≤ U·r/V` for `|μ| ≤ U/V`, `|z|² = 1`. -/
theorem circle_offset_bounded (μ U V r z : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] bounded (qmul μ (qmul (radiusPoint r one) z)) (U*r) V :=
  offset_bounded μ U V r _ hV hμ (circle_point r z hz)

/-! ### The distance to the centre and the position -/

/-- `|c − (c + w)| ≤ A/B` for `|w| ≤ A/B`. -/
theorem centre_near (c w A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] bounded w A B) : Γ ⊢[PRAAx] distanceBounded c (qadd c w) A B :=
  bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) (bounded_negative w A B hB hw)

/-- `|(c + w) − c| ≤ A/B` for `|w| ≤ A/B`. -/
theorem point_near (c w A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] bounded w A B) : Γ ⊢[PRAAx] distanceBounded (qadd c w) c A B :=
  distance_symmetric _ _ _ _ hB (centre_near c w A B hB hw)

/-- `|c + w| ≤ Qn/Qd` from `|c| ≤ Pn/Pd`, `|w| ≤ A/B` and `Pn/Pd + A/B ≤ Qn/Qd`. -/
theorem disk_point_position (c w Pn Pd A B Qn Qd : PTm n) (hPd : Γ ⊢[PRAAx] le one Pd)
    (hB : Γ ⊢[PRAAx] le one B) (hQd : Γ ⊢[PRAAx] le one Qd)
    (fit : Γ ⊢[PRAAx] le ((Pn*B+A*Pd)*Qd) (Qn*(Pd*B)))
    (hc : Γ ⊢[PRAAx] bounded c Pn Pd) (hw : Γ ⊢[PRAAx] bounded w A B) :
    Γ ⊢[PRAAx] bounded (qadd c w) Qn Qd :=
  bounded_radius_mono _ _ (Pd*B) Qn Qd (positive_product _ _ hPd hB) hQd fit
    (bounded_sum c w Pn Pd A B hPd hB hc hw)

/-! ### A separation after an offset -/

/-- **`|c − p| ≥ e/F` and `|w| ≤ A/B ≤ e/(2F)` give `|(c + w) − p| ≥ e/(2F)`.** -/
theorem disk_point_lower (c p w e F A B : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hB : Γ ⊢[PRAAx] le one B) (reach : Γ ⊢[PRAAx] le (A*(two*F)) (e*B))
    (far : Γ ⊢[PRAAx] lower (qsub c p) e F) (hw : Γ ⊢[PRAAx] bounded w A B) :
    Γ ⊢[PRAAx] lower (qsub (qadd c w) p) e (two*F) :=
  pole_guard p c e F w hF far
    (bounded_radius_mono w A B e (two*F) hB (positive_product two F Common.one_le_two hF) reach hw)

/-! ### The three separations on the closed disk and on the circle -/

/-- **The separations from `r0`, `chartOne r0`, `rb` at a point `c + μ·ζ`, `|ζ| ≤ r`, of the closed
disk**: half of the separations of the centre, if the radius `U·r/V` is at most half of each. -/
theorem disk_separations (rb r0 c μ r U V e0 F0 e1 F1 eb Fb ζ : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hF0 : Γ ⊢[PRAAx] le one F0) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hFb : Γ ⊢[PRAAx] le one Fb) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach0 : Γ ⊢[PRAAx] le (U*r*(two*F0)) (e0*V))
    (reach1 : Γ ⊢[PRAAx] le (U*r*(two*F1)) (e1*V))
    (reachb : Γ ⊢[PRAAx] le (U*r*(two*Fb)) (eb*V))
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1)
    (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hζ : Γ ⊢[PRAAx] bounded ζ r one) :
    Γ ⊢[PRAAx] lower (qsub (qadd c (qmul μ ζ)) r0) e0 (two*F0) ⋏
      lower (qsub (qadd c (qmul μ ζ)) (chartOne r0)) e1 (two*F1) ⋏
      lower (qsub (qadd c (qmul μ ζ)) rb) eb (two*Fb) :=
  have hw := offset_bounded μ U V r ζ hV hμ hζ
  .andI (disk_point_lower c r0 _ e0 F0 (U*r) V hF0 hV reach0 far0 hw)
    (.andI (disk_point_lower c (chartOne r0) _ e1 F1 (U*r) V hF1 hV reach1 far1 hw)
      (disk_point_lower c rb _ eb Fb (U*r) V hFb hV reachb farb hw))

/-- **The three separations of `circleData` at a point of the circle.** -/
theorem circle_separations (rb r0 c μ r U V e0 F0 e1 F1 eb Fb z : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hF0 : Γ ⊢[PRAAx] le one F0) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hFb : Γ ⊢[PRAAx] le one Fb) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach0 : Γ ⊢[PRAAx] le (U*r*(two*F0)) (e0*V))
    (reach1 : Γ ⊢[PRAAx] le (U*r*(two*F1)) (e1*V))
    (reachb : Γ ⊢[PRAAx] le (U*r*(two*Fb)) (eb*V))
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1)
    (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] lower (qsub (circlePoint c μ r z) r0) e0 (two*F0) ⋏
      lower (qsub (circlePoint c μ r z) (chartOne r0)) e1 (two*F1) ⋏
      lower (qsub (circlePoint c μ r z) rb) eb (two*Fb) :=
  disk_separations rb r0 c μ r U V e0 F0 e1 F1 eb Fb _ hV hF0 hF1 hFb hμ reach0 reach1 reachb far0
    far1 farb (circle_point r z hz)

#print axioms disk_point_canonical
#print axioms circle_offset_bounded
#print axioms centre_near
#print axioms point_near
#print axioms disk_point_position
#print axioms disk_point_lower
#print axioms disk_separations
#print axioms circle_separations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataPoints
