import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CircleDataUntwisted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CircleDataTwisted

/-!
# `circleData` on a small circle of a chart, from data at its centre

`UniformCapCircle.circleData rb r0 Ru Rt c μ r e F e₀ F₀ e₁ F₁ e_b F_b Un Ud Tn Td` states, at every
point `Z = circlePoint c μ r z`, `|z|² = 1`, of the circle `|ζ| = r` of the chart with the centre
`c` and the step vector `μ`: the separations of the two root lists from `Z`, the separations of `Z`
from `r0`, `chartOne r0`, `rb`, and the bounds of the two root sums at `Z`. From it
`UniformCapCircle.model_circle_of_data` bounds the model on the circle by constants without a list
length. Nothing produced `circleData`. Here it is derived from data at the ONE point `c`, for

    `Ru = append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`,
    `Rt = twistedRoots q d J kt`

(the untwisted list of the model of the stages `k`, `kp`, and the twisted list of the twist `d` of
the stage `kt`). Write `M = charCap q J`, `P = characterTable q J k kp`, `|μ| ≤ U/V`, and
`ρ = U·r/V` for the radius of the circle in the coordinate of the tables.

## Results (arbitrary terms, arbitrary context)

* `circle_data_point`: the seven statements of `circleData` at one point `circlePoint c μ r z`,
  `|z|² = 1` (`CircleDataUntwisted.circle_untwisted`, `CircleDataTwisted.circle_twisted`,
  `CircleDataPoints.circle_separations`, and `VerticalSchemaLists.apart_mono` to the common
  separation `1/F`);
* `circle_data_of_centre`: **`circleData rb r0 Ru Rt c μ r 1 F e₀ (2F₀) e₁ (2F₁) e_b (2F_b) Un Ud Tn 1`**
  with

      `Un/Ud = untwistedNum q J 16 a (2·D) B Ek / untwistedDen a Ek`
            `= 16·M^(count q + 1)·(2·D)/a + (count q + 1)·(2B + 16·M·2B²)/Ek`,
      `Tn    = (count q + 1)·(2·Mt·Bt + 1)`,

  exactly the form that `UniformCapCircle.model_circle_of_data` consumes;
* `model_circle_of_centre`: **`modelCircle K rb κ r0 Ru Wu Rt Wt c μ r pointNum pointDen`**, the
  bound of the model on the circle, from centre data alone.

## The hypotheses of `circle_data_of_centre`

| hypothesis | content | kind |
|---|---|---|
| `low` | `|P(c)| ≥ a/D`: the margin of the product of the character tables at the centre | **deep input** |
| `pass` | `passRows q d J ks c Bt`: every twisted table has the margin `4/Bt` at the centre, at the stage `ks` (from rows `twistRows … c B' Mt`: `CircleDataTwisted.pass_of_rows`, `Bt = 4·B'`) | **deep input** |
| `hc` | `c` is canonical | centre data |
| `hcp` | `|c| ≤ Pn/Pd` | centre data |
| `far0`, `far1`, `farb` | `|c − r0| ≥ e₀/F₀`, `|c − chartOne r0| ≥ e₁/F₁`, `|c − rb| ≥ e_b/F_b` | centre data |
| `hμ` | `|μ| ≤ U/V` | data of the chart |
| `fit` | `Pn/Pd + ρ ≤ anchor J − 7/16`: the closed disk lies in the fine disk | smallness of the radius (upper bound) |
| `hhalf` | `2·(16·(U·r)) ≤ V`: `ρ ≤ 1/32` | smallness of the radius (upper bound) |
| `room` | `2·(8·(16·M^(count q+1))·(U·r)·D) ≤ a·V`: `ρ ≤ (a/D)/(256·M^(count q+1))` | smallness of the radius (upper bound) |
| `reach` | `U·r·Dn ≤ V`: `ρ ≤ 1/Dn` | smallness of the radius (upper bound) |
| `reach0`, `reach1`, `reachb` | `U·r·2F₀ ≤ e₀·V`, `U·r·2F₁ ≤ e₁·V`, `U·r·2F_b ≤ e_b·V`: `ρ` at most half of each separation of the centre | smallness of the radius (upper bound) |
| `space` | `lipCap (q·d) J·Bt ≤ 2·Dn`: a lower bound on `Dn` (with `reach`: `ρ ≤ 2/(lipCap·Bt)` up to rounding) | guard |
| `hFu`, `hFt` | `untwistedSep q J D ≤ F`, `twistedSep q d J Bt ≤ F`: the common separation `1/F` | guard |
| `floor`, `small`, `hEk1`, `hEk2` | `(2·D)·M^(count q) ≤ B`, `2·B ≤ Ek`, `Ek ≤ 2^(k+1)`, `Ek ≤ 2^(kp+1)`: lower bounds on the stages `k`, `kp` | guard |
| `hv`, `hks`, `h550`, `smallT`, `stage`, `hM` | `phasePrecisionFloor v ≤ ks+1`, `ks ≤ kt`, `550 ≤ kt`, `2·Bt ≤ 2^(kt+1)`, `stageBudget·Bt ≤ 2^v`, `derivativeCap (q·d) J ≤ Mt`: lower bounds on the stages `ks`, `kt` and on `Mt` | guard |
| `hq`, `hk`, `hsp`, `hd`, `hpar`, `hgcd` | `1 ≤ q`, `550 ≤ k`, the success tag of the principal split, `d` an odd prime prime to `q` | guard |
| `hPd`, `hU`, `hV`, `hr`, `ha`, `hD`, `hB`, `hEk`, `hBt`, `hDn`, `hF0`, `hF1`, `hFb` | `1 ≤ ·` | guard |

`model_circle_of_centre` adds the hypotheses of `model_circle_of_data` on the model, none of which
concerns the circle: `hκ` (`κ ≐ logMean f Σ_u(r1) Σ_t(r1)`), `hWu`, `hWt` (the reduced weights),
`farU1`, `farT1` (the separation `1/F` of the two lists from `chartOne r0`), `lf` (`|f| ≥ fl/fv`),
`hK`, `hκb` (`|K| ≤ Kn/Kd`, `|κ| ≤ kn/kd`), and `1 ≤ Kd, kd, fl, fv, e₀, e₁, e_b`.

**Every smallness condition is an UPPER bound on the radius `ρ = U·r/V`** in terms of centre data:
the margin `a/D` (`room`), the margin `4/Bt` of the twist (`reach` with `space`), the three
separations of the centre (`reach0`, `reach1`, `reachb`), the position of the centre (`fit`), and
the absolute `ρ ≤ 1/32` (`hhalf`). That is expected: the data at one point control a disk whose
radius is proportional to the margins at that point. No hypothesis is a lower bound on the radius.

**No length of a root list occurs in any constant**: `F` is any common upper bound of
`untwistedSep q J D = 32·(16·M)·((2·D)·M^(count q))` and
`twistedSep q d J Bt = 32·(16·charCap (q·d) J)·Bt`; `Un`, `Ud`, `Tn` are displayed above; the separations are `e₀/(2F₀)`, `e₁/(2F₁)`,
`e_b/(2F_b)`. They contain `count q` (the number of characters modulo `q`), the caps `charCap`, the
two margins, the budget `B`, the precision `Ek` and the slope cap `Mt`; no `length Ru`, no
`length Rt`, no degree, no bound of the weights. Hence `pointNum`, `pointDen` of
`model_circle_of_centre` contain none.

## The points of the circle against the transfer lemmas

`circleData` quantifies over `circlePoint c μ r z` with `unitCircle z`, i.e.
`qnormSq z ≐ fraction one one`, for an arbitrary term `z`; no parametrisation of the circle occurs.
The transfer lemmas want a canonical point, a distance to the centre and a position in a disk of
the chart. All three are supplied (`CircleDataPoints`):

* canonicity holds for every `z` (`qadd` returns normalised rationals);
* `|circlePoint c μ r z − c| ≤ U·r/V` from `|μ| ≤ U/V` and `|z| ≤ 1`;
* the position `|circlePoint c μ r z| ≤ anchor J − 7/16` (the fine disk; it implies the anchor disk
  and the inner disk `innerNumerator J/128` with the room `1/16` that the twisted separation uses)
  from `hcp` and `fit`.

For a centre of the REAL mesh the pair `hcp`, `fit` is routine: `RealSegmentMesh.mesh_position`
gives `|c| ≤ anchor J − 1/2` and `CircleDataUntwisted.real_fit` derives `fit` from `hhalf`.

For a centre of a VERTICAL mesh it is not derivable from the positions stated in the tree: the
position lemmas of those meshes (`FinePositionVertex.fine_vertex_bound`, `fine_mirror_bound`,
`FinePositionMesh.fine_vert_position`, `fine_mirror_position`) state `|c| ≤ anchor J − 7/16`
exactly, with no room for a disk about `c`. A consumer has to supply `|c| ≤ Pn/Pd` with
`Pn/Pd + U·r/V ≤ anchor J − 7/16` (a position of the vertices with a slack of the radius of the
circle); it is the hypothesis pair `hcp`, `fit` here.

Not proved here (explicit hypotheses): all rows of the table; in particular the two deep inputs,
the margin of the product at the centre and the certificate of the twist at the centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_length subst_append)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (canonical evaluate qadd qmul positive_product subst_canonical
  subst_evaluate subst_qadd subst_qmul)
open GaussianRationalMetric (bounded qsub qnegative subst_bounded subst_qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TubeMarksNodes (factorsApart subst_factorsApart)
open WeightedContourTables (chartOne subst_chartOne)
open ReferenceModelAlgebra (logMean)
open FarRightSums (untwistedRoots twistedRoots)
open MarginFamilyCharacters (charCap subst_charCap)
open MarginFamilyCharacterMargin (characterTable)
open GridCoverSchema (subst_characterTable)
open RealSegmentMargin (subst_untwistedRoots)
open SegmentPositivityTwisted (coprimeTo subst_coprimeTo subst_twistedRoots)
open PrimeRemainderCauchyScaledCircle (unitCircle subst_unitCircle)
open ZeroFreeModelAlgebra (reducedFrom)
open VerticalSchemaLists (apart_mono)
open WindowTwoSidedMargin (untwistedNum untwistedDen)
open TwistAuditTransfer (lipCap stageBudget passRows subst_lipCap subst_stageBudget subst_passRows)
open UniformCapPoint (pointNum pointDen)
open UniformCapChart (modelCircle)
open UniformCapCircle (circlePoint circleData model_circle_of_data)
open CircleDataPoints (circle_separations)
open CircleDataUntwisted (untwistedSep untwisted_sep_positive circle_untwisted)
open CircleDataTwisted (twistedSep twisted_sep_positive circle_twisted)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One point of the circle -/

/-- **The seven statements of `circleData` at one point of the circle, from data at the centre.** -/
theorem circle_data_point
    (rb r0 c μ r U V Pn Pd q J k kp a D B Ek d ks kt v Bt Mt Dn e0 F0 e1 F1 eb Fb F z : PTm n)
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
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hpar : Γ ⊢[PRAAx] par d ≐ one)
    (hgcd : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hks : Γ ⊢[PRAAx] le ks kt)
    (h550 : Γ ⊢[PRAAx] le (num 550) kt) (smallT : Γ ⊢[PRAAx] le (two*Bt) (unit (succ kt)))
    (hBt : Γ ⊢[PRAAx] le one Bt) (hDn : Γ ⊢[PRAAx] le one Dn)
    (reach : Γ ⊢[PRAAx] le (U*r*Dn) V)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*Bt) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*Bt) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) Mt)
    (pass : Γ ⊢[PRAAx] passRows q d J ks c Bt)
    (hF0 : Γ ⊢[PRAAx] le one F0) (hF1 : Γ ⊢[PRAAx] le one F1) (hFb : Γ ⊢[PRAAx] le one Fb)
    (reach0 : Γ ⊢[PRAAx] le (U*r*(two*F0)) (e0*V))
    (reach1 : Γ ⊢[PRAAx] le (U*r*(two*F1)) (e1*V))
    (reachb : Γ ⊢[PRAAx] le (U*r*(two*Fb)) (eb*V))
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1)
    (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hFu : Γ ⊢[PRAAx] le (untwistedSep q J D) F)
    (hFt : Γ ⊢[PRAAx] le (twistedSep q d J Bt) F)
    (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx]
      factorsApart (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (circlePoint c μ r z) one F ⋏
      factorsApart (twistedRoots q d J kt) (circlePoint c μ r z) one F ⋏
      lower (qsub (circlePoint c μ r z) r0) e0 (two*F0) ⋏
      lower (qsub (circlePoint c μ r z) (chartOne r0)) e1 (two*F1) ⋏
      lower (qsub (circlePoint c μ r z) rb) eb (two*Fb) ⋏
      bounded
        (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
          (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)))
          (circlePoint c μ r z))
        (untwistedNum q J (num 16) a (two*D) B Ek) (untwistedDen a Ek) ⋏
      bounded (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt))
        (circlePoint c μ r z)) (succ (count q)*(two*Mt*Bt+one)) one := by
  have u := circle_untwisted q J k kp c μ r U V Pn Pd a D B Ek z hq hk hsp hc hcp hPd hU hV hr hμ
    fit ha hD hB hEk hEk1 hEk2 hhalf low room floor small hz
  have t := circle_twisted q d J ks kt v c μ r U V Pn Pd Bt Mt Dn z hq hd hpar hgcd hv hks h550
    smallT hc hcp hPd hV hμ fit hBt hDn reach space stage hM pass hz
  have s := circle_separations rb r0 c μ r U V e0 F0 e1 F1 eb Fb z hV hF0 hF1 hFb hμ reach0 reach1
    reachb far0 far1 farb hz
  have hFup := untwisted_sep_positive (Γ := Γ) q J D hD
  have hFtp := twisted_sep_positive (Γ := Γ) q d J Bt hBt
  have hF : Γ ⊢[PRAAx] le one F := le_trans hFup hFu
  exact .andI
    (apart_mono _ _ one _ one F hFup hF (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hFu)
      u.andE₁)
    (.andI
      (apart_mono _ _ one _ one F hFtp hF (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hFt)
        t.andE₂.andE₁)
      (.andI s.andE₁ (.andI s.andE₂.andE₁ (.andI s.andE₂.andE₂ (.andI u.andE₂ t.andE₂.andE₂)))))

/-! ### The circle -/

/-- **`circleData` on the circle `|ζ| = r` of the chart, from data at its centre**: the margin of
the product of the character tables and the certificate of the twist at the centre, the position
and the three separations of the centre, and upper bounds on the radius `U·r/V`. No list length
occurs in a constant. -/
theorem circle_data_of_centre
    (rb r0 c μ r U V Pn Pd q J k kp a D B Ek d ks kt v Bt Mt Dn e0 F0 e1 F1 eb Fb F : PTm n)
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
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hpar : Γ ⊢[PRAAx] par d ≐ one)
    (hgcd : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hks : Γ ⊢[PRAAx] le ks kt)
    (h550 : Γ ⊢[PRAAx] le (num 550) kt) (smallT : Γ ⊢[PRAAx] le (two*Bt) (unit (succ kt)))
    (hBt : Γ ⊢[PRAAx] le one Bt) (hDn : Γ ⊢[PRAAx] le one Dn)
    (reach : Γ ⊢[PRAAx] le (U*r*Dn) V)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*Bt) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*Bt) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) Mt)
    (pass : Γ ⊢[PRAAx] passRows q d J ks c Bt)
    (hF0 : Γ ⊢[PRAAx] le one F0) (hF1 : Γ ⊢[PRAAx] le one F1) (hFb : Γ ⊢[PRAAx] le one Fb)
    (reach0 : Γ ⊢[PRAAx] le (U*r*(two*F0)) (e0*V))
    (reach1 : Γ ⊢[PRAAx] le (U*r*(two*F1)) (e1*V))
    (reachb : Γ ⊢[PRAAx] le (U*r*(two*Fb)) (eb*V))
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1)
    (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hFu : Γ ⊢[PRAAx] le (untwistedSep q J D) F)
    (hFt : Γ ⊢[PRAAx] le (twistedSep q d J Bt) F) :
    Γ ⊢[PRAAx] circleData rb r0
      (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) (twistedRoots q d J kt)
      c μ r one F e0 (two*F0) e1 (two*F1) eb (two*Fb)
      (untwistedNum q J (num 16) a (two*D) B Ek) (untwistedDen a Ek)
      (succ (count q)*(two*Mt*Bt+one)) one := by
  have hgcd' : Γ ⊢[PRAAx] coprimeTo q d := hgcd
  unfold circleData
  ipra_enter [hz] with [hq, hk, hsp, hc, hcp, hPd, hU, hV, hr, hμ, fit, ha, hD, hB, hEk, hEk1, hEk2,
      hhalf, low, room, floor, small, hd, hpar, hgcd', hv, hks, h550, smallT, hBt, hDn, reach,
      space, stage, hM, pass, hF0, hF1, hFb, reach0, reach1, reachb, far0, far1, farb, hFu, hFt]
    using [subst_canonical, subst_bounded, subst_lower, subst_evaluate, subst_qsub, subst_qadd,
      subst_qmul, subst_characterTable, PrincipalTaylorSplit.subst_status,
      PrincipalTaylorSplit.subst_roots, subst_untwistedRoots, subst_twistedRoots, subst_append,
      subst_length, subst_anchor, subst_charCap, subst_unit, GeneratedExponentTables.subst_count,
      AnalyticNumberTheory.Fermat.subst_prime, subst_coprimeTo,
      CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
      RetainedTaylorUniformDerivativeBound.subst_derivativeCap, subst_lipCap, subst_stageBudget,
      subst_passRows, subst_chartOne, subst_rootSum, subst_factorsApart, subst_unitCircle,
      subst_radiusPoint, PTm.subst_num]
  exact circle_data_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0)
    hq hk hsp hc hcp hPd hU hV hr hμ fit ha hD hB hEk hEk1 hEk2 hhalf low room floor small hd hpar
    hgcd' hv hks h550 smallT hBt hDn reach space stage hM pass hF0 hF1 hFb reach0 reach1 reachb far0
    far1 farb hFu hFt hz

/-! ### The model on the circle -/

/-- **The model is bounded on the circle `|ζ| = r` of the chart by constants that contain no list
length, from data at the centre of the circle.** -/
theorem model_circle_of_centre
    (K κ f Wu Wt Kn Kd kn kd fl fv : PTm n)
    (rb r0 c μ r U V Pn Pd q J k kp a D B Ek d ks kt v Bt Mt Dn e0 F0 e1 F1 eb Fb F : PTm n)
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
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hpar : Γ ⊢[PRAAx] par d ≐ one)
    (hgcd : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hks : Γ ⊢[PRAAx] le ks kt)
    (h550 : Γ ⊢[PRAAx] le (num 550) kt) (smallT : Γ ⊢[PRAAx] le (two*Bt) (unit (succ kt)))
    (hBt : Γ ⊢[PRAAx] le one Bt) (hDn : Γ ⊢[PRAAx] le one Dn)
    (reach : Γ ⊢[PRAAx] le (U*r*Dn) V)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*Bt) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*Bt) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) Mt)
    (pass : Γ ⊢[PRAAx] passRows q d J ks c Bt)
    (hF0 : Γ ⊢[PRAAx] le one F0) (hF1 : Γ ⊢[PRAAx] le one F1) (hFb : Γ ⊢[PRAAx] le one Fb)
    (reach0 : Γ ⊢[PRAAx] le (U*r*(two*F0)) (e0*V))
    (reach1 : Γ ⊢[PRAAx] le (U*r*(two*F1)) (e1*V))
    (reachb : Γ ⊢[PRAAx] le (U*r*(two*Fb)) (eb*V))
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1)
    (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hFu : Γ ⊢[PRAAx] le (untwistedSep q J D) F)
    (hFt : Γ ⊢[PRAAx] le (twistedSep q d J Bt) F)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (he1 : Γ ⊢[PRAAx] le one e1) (heb : Γ ⊢[PRAAx] le one eb)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f
      (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))) (chartOne r0))
      (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt)) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu
      (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) (qnegative (reciprocal f))
      r0 (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt (twistedRoots q d J kt) (reciprocal f) r0
      (length (twistedRoots q d J kt)))
    (farU1 : Γ ⊢[PRAAx] factorsApart
      (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) (chartOne r0) one F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (twistedRoots q d J kt) (chartOne r0) one F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] modelCircle K rb κ r0
      (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) Wu
      (twistedRoots q d J kt) Wt c μ r
      (pointNum Kn Kd kn kd fl fv e0 (two*F0) e1 (two*F1) eb (two*Fb)
        (untwistedNum q J (num 16) a (two*D) B Ek) (untwistedDen a Ek)
        (succ (count q)*(two*Mt*Bt+one)) one)
      (pointDen Kd kd fl e0 e1 eb (untwistedDen a Ek) one) :=
  model_circle_of_data K rb κ f r0 _ Wu _ Wt c μ r one F Kn Kd kn kd fl fv e0 (two*F0) e1 (two*F1)
    eb (two*Fb) _ _ _ one (le_refl one) (le_trans (untwisted_sep_positive q J D hD) hFu) hKd hkd hfl
    hfv he0 (positive_product two F0 Common.one_le_two hF0) he1
    (positive_product two F1 Common.one_le_two hF1) heb
    (positive_product two Fb Common.one_le_two hFb) (positive_product a Ek ha hEk) (le_refl one) hκ
    hWu hWt farU1 farT1 lf hK hκb
    (circle_data_of_centre rb r0 c μ r U V Pn Pd q J k kp a D B Ek d ks kt v Bt Mt Dn e0 F0 e1 F1 eb
      Fb F hq hk hsp hc hcp hPd hU hV hr hμ fit ha hD hB hEk hEk1 hEk2 hhalf low room floor small hd
      hpar hgcd hv hks h550 smallT hBt hDn reach space stage hM pass hF0 hF1 hFb reach0 reach1
      reachb far0 far1 farb hFu hFt)

#print axioms circle_data_point
#print axioms circle_data_of_centre
#print axioms model_circle_of_centre

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataJoin
