import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CircleDataPoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LandauAuditApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowTwoSidedMargin

/-!
# The untwisted half of `circleData` on a small disk, from a margin of the product at the centre

Notation of `WindowTwoSidedMargin`: `P = characterTable q J k kp` the product of the `count q + 1`
scheduled tables of the characters modulo `q`, `M = charCap q J` their common cap,
`L = append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)` the untwisted list of the
model, `Σ_u = rootSum L (length L)`. The chart of `UniformCapCircle`: centre `c`, step vector `μ`,
`|μ| ≤ U/V`, the points `c + μ·ζ`, `|ζ| ≤ r`; the radius of the disk in the coordinate of the
tables is `U·r/V`.

`UniformCapCircle.circleData` asks, at every point `Z` of the circle `|ζ| = r`, for the separation
`factorsApart L Z e F` and a bound of `Σ_u(Z)`. Here both are derived at every point of the CLOSED
disk `|ζ| ≤ r` from ONE margin `|P(c)| ≥ a/D` at the centre.

## Results (arbitrary terms, arbitrary context)

* `near_untwisted`: at a canonical point `y` of the fine disk (`|y| ≤ anchor J − 7/16`) with
  `|y − x| ≤ e/F`, `x` a canonical point of the fine disk with `|P(x)| ≥ a/D`:

      `factorsApart L y 1 (untwistedSep q J D)`,
          `untwistedSep q J D = 32·(16·M)·((2·D)·M^(count q))`,
      `|Σ_u(y)| ≤ untwistedNum q J 16 a (2·D) B Ek / untwistedDen a Ek`
                `= 16·M^(count q + 1)·(2·D)/a + (count q + 1)·(2B + 16·M·2B²)/Ek`

  (`FinePositionApart.fine_between_margin` for the margin `a/(2·D)` at `y`, then
  `VerticalSchemaApart.model_list_apart` and `WindowTwoSidedMargin.untwisted_bound_of_margin` at
  `y` with the caps `FinePositionApart.fine_point_caps` of radius `1/16`);
* `centre_fine`, `disk_point_fine`: the centre and every point `c + w`, `|w| ≤ A/B`, lie in the fine
  disk if `|c| ≤ Pn/Pd` and `Pn/Pd + A/B ≤ anchor J − 7/16`;
* `real_fit`: for a centre with `|c| ≤ anchor J − 1/2` (the position of the points of the real mesh,
  `RealSegmentMesh.mesh_position`: `Pn = 8·anchor J − 4`, `Pd = 8`) the inequality `fit` follows
  from `hhalf`: a disk of radius at most `1/32 ≤ 1/16` about such a centre lies in the fine disk;
* `disk_untwisted`: **the two statements at every point `c + μ·ζ`, `|ζ| ≤ r`, of the closed disk**;
* `circle_untwisted`: at every point `circlePoint c μ r z`, `|z|² = 1`, of the circle.

## The smallness conditions on the radius

Both are UPPER bounds on the radius `ρ = U·r/V` of the disk in terms of the margin at the centre
and of fixed constants. That is expected: a margin of `P` at one point says nothing beyond the
distance at which the Lipschitz loss of `P` exhausts it.

* `hhalf : 2·(16·(U·r)) ≤ V`, i.e. `ρ ≤ 1/32` (the disk lies in the disk of the caps of radius
  `1/16` about the centre, with half of it to spare);
* `room : 2·(8·(16·M^(count q + 1))·(U·r)·D) ≤ a·V`, i.e. `ρ ≤ (a/D)/(256·M^(count q + 1))`: the
  Lipschitz loss `8·16·M^(count q + 1)·ρ` of the product is at most half of the margin `a/D`.

## The constants

`untwistedSep`, `untwistedNum`, `untwistedDen` contain `M`, `count q` (the number of characters),
the margin `a/D`, the budget `B` and the precision `Ek` of the splits. **They contain no length of a
root list, no degree, no bound of the weights of the model.**

Not proved here (explicit hypotheses): the margin `|P(c)| ≥ a/D` at the centre (the deep input);
`c` canonical and its position `|c| ≤ Pn/Pd` with `Pn/Pd + U·r/V ≤ anchor J − 7/16` (`fit`: the
whole disk lies in the fine disk); `1 ≤ q`, `550 ≤ k`, the success tag of the principal split;
`|μ| ≤ U/V`; `1 ≤ a, D, B, Ek, U, r, V, Pd`; the stage conditions `(2·D)·M^(count q) ≤ B`,
`2·B ≤ Ek`, `Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`; the two smallness conditions on the radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataUntwisted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (canonical evaluate qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open TubeMarksNodes (factorsApart)
open FarRightSums (untwistedRoots)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open FinePositionApart (fine_point_caps fine_anchor fine_between_margin)
open VerticalSchemaApart (model_list_apart)
open WindowTwoSidedMargin (untwistedNum untwistedDen untwisted_bound_of_margin)
open UniformCapChart (circle_point)
open UniformCapCircle (circlePoint)
open CircleDataPoints (disk_point_canonical offset_bounded point_near disk_point_position)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The constants -/

/-- The denominator of the separation of the untwisted list from a point near a point with the
margin `a/D`: `32·(16·M)·((2·D)·M^(count q))`, `M = charCap q J`. No list length occurs. -/
abbrev untwistedSep (q J D : PTm n) : PTm n :=
  num 32*(num 16*charCap q J)*((two*D) * pw (charCap q J) (count q))

theorem untwisted_sep_positive (q J D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (untwistedSep q J D) := by
  ipra_pos [MarginFamilyCharacterMargin.cap_positive (Γ := Γ) q J]

/-! ### A point near a point with a margin -/

/-- **The untwisted list and the untwisted root sum at a canonical point of the fine disk near a
point with a margin of the product.** -/
theorem near_untwisted (q J k kp x y a D e F B Ek : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (hy : Γ ⊢[PRAAx] canonical y)
    (hyb : Γ ⊢[PRAAx] bounded y (monus (num 16*anchor J) (num 7)) (num 16))
    (ha : Γ ⊢[PRAAx] le one a) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B) (hEk : Γ ⊢[PRAAx] le one Ek)
    (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k))) (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (near : Γ ⊢[PRAAx] distanceBounded y x e F) (hhalf : Γ ⊢[PRAAx] le (two*(num 16*e)) F)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le
      (two*(num 8*(num 16*pw (charCap q J) (succ (count q)))*e*D)) (a*F))
    (floor : Γ ⊢[PRAAx] le ((two*D) * pw (charCap q J) (count q)) B)
    (small : Γ ⊢[PRAAx] le (two*B) Ek) :
    Γ ⊢[PRAAx]
      factorsApart (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) y one
        (untwistedSep q J D) ⋏
      bounded
        (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
          (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))) y)
        (untwistedNum q J (num 16) a (two*D) B Ek) (untwistedDen a Ek) := by
  have hq' : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le hq
  have h2D : Γ ⊢[PRAAx] le one (two*D) := by ipra_pos
  have m : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) y) a (two*D) :=
    fine_between_margin q J k kp x y a D e F hq' hx hxb hy he hF hD near hhalf low room
  have stage : Γ ⊢[PRAAx] le (two*((two*D) * pw (charCap q J) (count q))) Ek :=
    le_trans (mul_le_mul_left two floor) small
  have floor' : Γ ⊢[PRAAx] le ((two*D) * pw (charCap q J) (count q)) (a*B) := by
    ipra_le! with [floor, ha]
  exact .andI
    (model_list_apart q J k kp y a (two*D) hq' hk hsp hy hyb ha h2D m (le_trans stage hEk1)
      (le_trans stage hEk2))
    (untwisted_bound_of_margin q J k kp y (num 16) a (two*D) B Ek hq' hk hsp hy
      (fine_anchor J y hyb) (by ipra_pos) ha h2D hB hEk hEk1 hEk2
      (fine_point_caps q J k kp y hq' hyb) m floor' small)

/-! ### The fine disk -/

/-- The centre lies in the fine disk if `Pn/Pd + A/B ≤ anchor J − 7/16`. -/
theorem centre_fine (J c Pn Pd A B : PTm n) (hPd : Γ ⊢[PRAAx] le one Pd)
    (hB : Γ ⊢[PRAAx] le one B)
    (fit : Γ ⊢[PRAAx] le ((Pn*B+A*Pd)*num 16) (monus (num 16*anchor J) (num 7)*(Pd*B)))
    (hc : Γ ⊢[PRAAx] bounded c Pn Pd) :
    Γ ⊢[PRAAx] bounded c (monus (num 16*anchor J) (num 7)) (num 16) :=
  bounded_radius_mono c (Pn*B+A*Pd) (Pd*B) _ (num 16) (positive_product _ _ hPd hB) (by ipra_pos)
    fit
    (bounded_radius_mono c Pn Pd (Pn*B+A*Pd) (Pd*B) hPd (positive_product _ _ hPd hB)
      (le_of_eq_add (d := A*Pd*Pd) (by ipra_ring)) hc)

/-- Every point `c + w`, `|w| ≤ A/B`, lies in the fine disk if `Pn/Pd + A/B ≤ anchor J − 7/16`. -/
theorem disk_point_fine (J c w Pn Pd A B : PTm n) (hPd : Γ ⊢[PRAAx] le one Pd)
    (hB : Γ ⊢[PRAAx] le one B)
    (fit : Γ ⊢[PRAAx] le ((Pn*B+A*Pd)*num 16) (monus (num 16*anchor J) (num 7)*(Pd*B)))
    (hc : Γ ⊢[PRAAx] bounded c Pn Pd) (hw : Γ ⊢[PRAAx] bounded w A B) :
    Γ ⊢[PRAAx] bounded (qadd c w) (monus (num 16*anchor J) (num 7)) (num 16) :=
  disk_point_position c w Pn Pd A B _ (num 16) hPd hB (by ipra_pos) fit hc hw

/-- **The inequality `fit` for a centre of the real mesh**: `|c| ≤ (8·anchor J − 4)/8` and a radius
`U·r/V ≤ 1/32` (`hhalf`) give `(8·anchor J − 4)/8 + U·r/V ≤ (16·anchor J − 7)/16`. -/
theorem real_fit (J U V r : PTm n) (hhalf : Γ ⊢[PRAAx] le (two*(num 16*(U*r))) V) :
    Γ ⊢[PRAAx] le ((monus (num 8*anchor J) (num 4)*V+U*r*num 8)*num 16)
      (monus (num 16*anchor J) (num 7)*(num 8*V)) := by
  have h4 : Γ ⊢[PRAAx] le (num 4) (num 8*anchor J) := by
    have := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J; ipra_le!
  have e8 := natEq (eq_add_of_le h4)
  have e16 := natEq (eq_add_of_le (FinePositionVertex.seven_le_anchor (Γ := Γ) J))
  ipra_le 4 * sl hhalf + 4 * 𝔞 V with 16 * 𝔞 V * e8 - 8 * 𝔞 V * e16

/-! ### The closed disk and the circle -/

/-- **The untwisted half at every point of the closed disk `|ζ| ≤ r` of the chart**, from the
margin `a/D` of the product at the centre. The radius `U·r/V` is bounded above by `hhalf` and
`room`. -/
theorem disk_untwisted (q J k kp c μ r U V Pn Pd a D B Ek ζ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hc : Γ ⊢[PRAAx] canonical c) (hcp : Γ ⊢[PRAAx] bounded c Pn Pd)
    (hPd : Γ ⊢[PRAAx] le one Pd) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (fit : Γ ⊢[PRAAx] le ((Pn*V+U*r*Pd)*num 16) (monus (num 16*anchor J) (num 7)*(Pd*V)))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek)
    (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k))) (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (hhalf : Γ ⊢[PRAAx] le (two*(num 16*(U*r))) V)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) c) a D)
    (room : Γ ⊢[PRAAx] le
      (two*(num 8*(num 16*pw (charCap q J) (succ (count q)))*(U*r)*D)) (a*V))
    (floor : Γ ⊢[PRAAx] le ((two*D) * pw (charCap q J) (count q)) B)
    (small : Γ ⊢[PRAAx] le (two*B) Ek)
    (hζ : Γ ⊢[PRAAx] bounded ζ r one) :
    Γ ⊢[PRAAx]
      factorsApart (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (qadd c (qmul μ ζ)) one (untwistedSep q J D) ⋏
      bounded
        (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
          (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
          (qadd c (qmul μ ζ)))
        (untwistedNum q J (num 16) a (two*D) B Ek) (untwistedDen a Ek) :=
  have hw := offset_bounded μ U V r ζ hV hμ hζ
  near_untwisted q J k kp c (qadd c (qmul μ ζ)) a D (U*r) V B Ek hq hk hsp hc
    (centre_fine J c Pn Pd (U*r) V hPd hV fit hcp) (disk_point_canonical c _)
    (disk_point_fine J c _ Pn Pd (U*r) V hPd hV fit hcp hw) ha (positive_product _ _ hU hr) hV hD hB
    hEk hEk1 hEk2 (point_near c _ (U*r) V hV hw) hhalf low room floor small

/-- **The untwisted half at every point of the circle `|ζ| = r` of the chart**, in the form of
`UniformCapCircle.circleData`. -/
theorem circle_untwisted (q J k kp c μ r U V Pn Pd a D B Ek z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hc : Γ ⊢[PRAAx] canonical c) (hcp : Γ ⊢[PRAAx] bounded c Pn Pd)
    (hPd : Γ ⊢[PRAAx] le one Pd) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (fit : Γ ⊢[PRAAx] le ((Pn*V+U*r*Pd)*num 16) (monus (num 16*anchor J) (num 7)*(Pd*V)))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek)
    (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k))) (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (hhalf : Γ ⊢[PRAAx] le (two*(num 16*(U*r))) V)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) c) a D)
    (room : Γ ⊢[PRAAx] le
      (two*(num 8*(num 16*pw (charCap q J) (succ (count q)))*(U*r)*D)) (a*V))
    (floor : Γ ⊢[PRAAx] le ((two*D) * pw (charCap q J) (count q)) B)
    (small : Γ ⊢[PRAAx] le (two*B) Ek)
    (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx]
      factorsApart (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (circlePoint c μ r z) one (untwistedSep q J D) ⋏
      bounded
        (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
          (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
          (circlePoint c μ r z))
        (untwistedNum q J (num 16) a (two*D) B Ek) (untwistedDen a Ek) :=
  disk_untwisted q J k kp c μ r U V Pn Pd a D B Ek _ hq hk hsp hc hcp hPd hU hV hr hμ fit ha hD hB
    hEk hEk1 hEk2 hhalf low room floor small (circle_point r z hz)

#print axioms near_untwisted
#print axioms centre_fine
#print axioms disk_point_fine
#print axioms real_fit
#print axioms disk_untwisted
#print axioms circle_untwisted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataUntwisted
