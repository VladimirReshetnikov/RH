import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CircleDataPoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinePositionApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditApart

/-!
# The twisted half of `circleData` on a small disk, from a certificate of the twist at the centre

Notation of `TwistAuditTransfer`: `d` an odd prime prime to `q`, the twists
`e_o = entry (table q d) o`, `o ≤ count q`, at the level `q·d`, their scheduled tables
`C_{o,k} = ownTable (q·d) e_o J k`, the twisted list `twistedRoots q d J kt` of the split stage
`kt`, `Σ_t = rootSum (twistedRoots q d J kt) (length …)`. The certificate at a point `w` and a stage
`ks` is `passRows q d J ks w B`: `|C_{o,ks}(w)| ≥ 4/B` for every `o < count q + 1`. The chart of
`UniformCapCircle`: centre `c`, step vector `μ`, `|μ| ≤ U/V`, the points `c + μ·ζ`, `|ζ| ≤ r`; the
radius of the disk in the coordinate of the tables is `U·r/V`.

`UniformCapCircle.circleData` asks, at every point `Z` of the circle `|ζ| = r`, for the separation
`factorsApart (twistedRoots …) Z e F` and a bound of `Σ_t(Z)`. Here both are derived at every point
of the CLOSED disk `|ζ| ≤ r` from the certificate at the centre alone.

## Results (arbitrary terms, arbitrary context)

* `fine_inner_disk`: a point of the fine disk `|x| ≤ anchor J − 7/16` lies in the inner disk
  `|x| ≤ innerNumerator J/128` of the nonprincipal tables (`FinePositionVertex.fine_inner`,
  `fit_fine_nonprincipal`): the single position `|·| ≤ anchor J − 7/16` serves the untwisted and the
  twisted half;
* `twisted_gap`: for the separation `1/(32·(16·C)·B)`, `C = charCap (q·d) J`, the inequality `gap`
  of `TwistAuditApart.twisted_apart_of_rows` follows from `2·B ≤ 2^(kt+1)`;
* `near_twisted`: at a canonical point `y` of the fine disk with `|w − y| ≤ 1/Dn`, `w` a canonical
  point of the fine disk with the certificate, and at every stage `kt ≥ ks`:

      `twistRows q d J kt y B M`,
      `factorsApart (twistedRoots q d J kt) y 1 (twistedSep q d J B)`,
          `twistedSep q d J B = 32·(16·charCap (q·d) J)·B`,
      `|Σ_t(y)| ≤ (count q + 1)·(2·M·B + 1)`

  (`TwistAuditTransfer.rows_of_pass`, `TwistAuditApart.twisted_apart_of_rows` with `Dc = 16`,
  `TwistAuditTransfer.twisted_sum_uniform`);
* `disk_twisted`: **the three statements at every point `c + μ·ζ`, `|ζ| ≤ r`, of the closed disk**;
* `circle_twisted`: at every point `circlePoint c μ r z`, `|z|² = 1`, of the circle;
* `pass_of_rows`: `twistRows q d J ks w B M` (the margin `1/B` of every twisted table at `w`) gives
  the certificate `passRows q d J ks w (4·B)`: the rows at the centre can stand in for the
  certificate at the cost of a factor four in `B`.

## The smallness condition on the radius

One UPPER bound on the radius `ρ = U·r/V`:

* `reach : U·r·Dn ≤ V`, i.e. `ρ ≤ 1/Dn`, where `Dn` is any natural with
  `space : lipCap (q·d) J·B ≤ 2·Dn`. Together: `ρ ≤ 2/(lipCap (q·d) J·B)` up to the rounding of
  `Dn`: the Lipschitz loss of a twisted table over the disk is at most half of its margin `4/B` at
  the centre. That is expected.

## The constants

`twistedSep` and the bound `(count q + 1)·(2·M·B + 1)` contain the cap `charCap (q·d) J`, the
number `count q + 1` of the twists, the margin `B` of the certificate and the slope cap
`M ≥ derivativeCap (q·d) J`. **They contain no length of a root list, no stage, no margin of the
untwisted tables.**

Not proved here (explicit hypotheses): the certificate `passRows q d J ks c B` at the centre (the
deep input: the analytic content of the twist choice); `c` canonical and its position
`|c| ≤ Pn/Pd` with `Pn/Pd + U·r/V ≤ anchor J − 7/16` (`fit`); `1 ≤ q`, `d` an odd prime prime to
`q`; `phasePrecisionFloor v ≤ ks + 1`, `ks ≤ kt`, `550 ≤ kt`, `2·B ≤ 2^(kt+1)`,
`stageBudget·B ≤ 2^v`, `derivativeCap (q·d) J ≤ M`; `|μ| ≤ U/V`; `1 ≤ B, Dn, V, Pd`; `space` and
`reach`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataTwisted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (canonical qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open JoinNoGoOrder (lower_mono)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TubeMarksNodes (factorsApart)
open FarRightSums (twistedRoots)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (cap_positive)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open FinePositionVertex (fine_inner fit_fine_nonprincipal)
open FinePositionApart (fine_anchor fine_apart_denominator)
open SegmentPositivityTwisted (twistRow twistRows subst_twistRows twist_row_at)
open TwistAuditTransfer (lipCap stageBudget passRow passRows rows_of_pass twisted_sum_uniform)
open TwistAuditApart (twisted_apart_of_rows)
open UniformCapChart (circle_point)
open UniformCapCircle (circlePoint)
open CircleDataPoints (disk_point_canonical offset_bounded centre_near disk_point_position)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constants and the positions -/

/-- The denominator of the separation of the twisted list from a point with the rows of margin
`1/B`: `32·(16·charCap (q·d) J)·B`. No list length and no stage occur. -/
abbrev twistedSep (q d J B : PTm n) : PTm n := num 32*(num 16*charCap (q*d) J)*B

theorem twisted_sep_positive (q d J B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (twistedSep q d J B) :=
  (fine_apart_denominator (charCap (q*d) J) B (cap_positive (q*d) J) hB).1

/-- A point of the fine disk lies in the inner disk of the nonprincipal tables. -/
theorem fine_inner_disk (J x : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16)) :
    Γ ⊢[PRAAx] bounded x (innerNumerator J) (num 128) :=
  bounded_radius_mono x _ (num 128) _ (num 128) (by ipra_pos) (by ipra_pos)
    (by ipra_le! with [fit_fine_nonprincipal (Γ := Γ) J]) (fine_inner J x hx)

/-- The inequality `gap` of `twisted_apart_of_rows` for the separation `1/(32·(16·C)·B)`, from
`2·B ≤ 2^(kt+1)`. -/
theorem twisted_gap (C B kt : PTm n) (hC : Γ ⊢[PRAAx] le one C) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kt))) :
    Γ ⊢[PRAAx] lt ((num 8*(num 16*C)*one*unit (succ kt)+num 32*(num 16*C)*B)*B)
      (one*(unit (succ kt)*(num 32*(num 16*C)*B))) := by
  have h1 : Γ ⊢[PRAAx] le (C*B*(two*B)) (C*B*unit (succ kt)) := mul_le_mul_left (C*B) small
  have h2 : Γ ⊢[PRAAx] le one (C*B*unit (succ kt)) :=
    positive_product _ _ (positive_product _ _ hC hB) (unit_positive _)
  ipra_le! with [h1, h2]

/-! ### A point near a point with the certificate -/

/-- **The rows, the separation of the twisted list and the bound of the twisted root sum at a
canonical point of the fine disk near a point with the certificate.** -/
theorem near_twisted (q d J ks kt v y w B M Dn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hk : Γ ⊢[PRAAx] le ks kt)
    (h550 : Γ ⊢[PRAAx] le (num 550) kt) (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kt)))
    (hyc : Γ ⊢[PRAAx] canonical y)
    (hyb : Γ ⊢[PRAAx] bounded y (monus (num 16*anchor J) (num 7)) (num 16))
    (hwc : Γ ⊢[PRAAx] canonical w)
    (hwb : Γ ⊢[PRAAx] bounded w (monus (num 16*anchor J) (num 7)) (num 16))
    (hB : Γ ⊢[PRAAx] le one B) (hDn : Γ ⊢[PRAAx] le one Dn)
    (near : Γ ⊢[PRAAx] distanceBounded w y one Dn)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*B) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) M)
    (pass : Γ ⊢[PRAAx] passRows q d J ks w B) :
    Γ ⊢[PRAAx] twistRows q d J kt y B M ⋏
      factorsApart (twistedRoots q d J kt) y one (twistedSep q d J B) ⋏
      bounded (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt)) y)
        (succ (count q)*(two*M*B+one)) one := by
  have hC := cap_positive (Γ := Γ) (q*d) J
  have den := fine_apart_denominator (charCap (q*d) J) B hC hB
  have rows : Γ ⊢[PRAAx] twistRows q d J kt y B M :=
    rows_of_pass q d J ks kt v y w B M Dn hq hd hpar hc hv hk hyc (fine_inner_disk J y hyb) hwc
      (fine_inner_disk J w hwb) hB hDn near space stage hM pass
  exact .andI rows (.andI
    (twisted_apart_of_rows q d J kt y B M (num 8*monus (num 16*anchor J) (num 7)) (num 16) one
      (twistedSep q d J B) hq hd hpar hc h550 hyc (fine_anchor J y hyb) (fine_inner J y hyb)
      (fit_fine_nonprincipal J) (by ipra_pos) den.1 hB den.2
      (twisted_gap (charCap (q*d) J) B kt hC hB small) rows)
    (twisted_sum_uniform q d J kt y B M hq hd hpar hc h550 (fine_anchor J y hyb) hB small rows))

/-! ### The closed disk and the circle -/

/-- **The twisted half at every point of the closed disk `|ζ| ≤ r` of the chart**, from the
certificate at the centre. The radius `U·r/V` is bounded above by `reach` (and `space`). -/
theorem disk_twisted (q d J ks kt v c μ r U V Pn Pd B M Dn ζ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hk : Γ ⊢[PRAAx] le ks kt)
    (h550 : Γ ⊢[PRAAx] le (num 550) kt) (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kt)))
    (hcc : Γ ⊢[PRAAx] canonical c) (hcp : Γ ⊢[PRAAx] bounded c Pn Pd)
    (hPd : Γ ⊢[PRAAx] le one Pd) (hV : Γ ⊢[PRAAx] le one V)
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (fit : Γ ⊢[PRAAx] le ((Pn*V+U*r*Pd)*num 16) (monus (num 16*anchor J) (num 7)*(Pd*V)))
    (hB : Γ ⊢[PRAAx] le one B) (hDn : Γ ⊢[PRAAx] le one Dn)
    (reach : Γ ⊢[PRAAx] le (U*r*Dn) V)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*B) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) M)
    (pass : Γ ⊢[PRAAx] passRows q d J ks c B)
    (hζ : Γ ⊢[PRAAx] bounded ζ r one) :
    Γ ⊢[PRAAx] twistRows q d J kt (qadd c (qmul μ ζ)) B M ⋏
      factorsApart (twistedRoots q d J kt) (qadd c (qmul μ ζ)) one (twistedSep q d J B) ⋏
      bounded (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt))
        (qadd c (qmul μ ζ))) (succ (count q)*(two*M*B+one)) one :=
  have h16 : Γ ⊢[PRAAx] le one (num 16 : PTm n) := by ipra_pos
  have hPV := positive_product _ _ hPd hV
  have hw := offset_bounded μ U V r ζ hV hμ hζ
  have hcb : Γ ⊢[PRAAx] bounded c (monus (num 16*anchor J) (num 7)) (num 16) :=
    bounded_radius_mono c (Pn*V+U*r*Pd) (Pd*V) _ (num 16) hPV h16 fit
      (bounded_radius_mono c Pn Pd (Pn*V+U*r*Pd) (Pd*V) hPd hPV
        (le_of_eq_add (d := U*r*Pd*Pd) (by ipra_ring)) hcp)
  near_twisted q d J ks kt v (qadd c (qmul μ ζ)) c B M Dn hq hd hpar hc hv hk h550 small
    (disk_point_canonical c _)
    (disk_point_position c _ Pn Pd (U*r) V _ (num 16) hPd hV h16 fit hcp hw) hcc hcb hB hDn
    (centre_near c _ one Dn hDn
      (bounded_radius_mono _ (U*r) V one Dn hV hDn
        (le_congr (.eqRefl _) (one_mul V).eqSymm reach) hw))
    space stage hM pass

/-- **The twisted half at every point of the circle `|ζ| = r` of the chart**, in the form of
`UniformCapCircle.circleData`. -/
theorem circle_twisted (q d J ks kt v c μ r U V Pn Pd B M Dn z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hk : Γ ⊢[PRAAx] le ks kt)
    (h550 : Γ ⊢[PRAAx] le (num 550) kt) (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kt)))
    (hcc : Γ ⊢[PRAAx] canonical c) (hcp : Γ ⊢[PRAAx] bounded c Pn Pd)
    (hPd : Γ ⊢[PRAAx] le one Pd) (hV : Γ ⊢[PRAAx] le one V)
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (fit : Γ ⊢[PRAAx] le ((Pn*V+U*r*Pd)*num 16) (monus (num 16*anchor J) (num 7)*(Pd*V)))
    (hB : Γ ⊢[PRAAx] le one B) (hDn : Γ ⊢[PRAAx] le one Dn)
    (reach : Γ ⊢[PRAAx] le (U*r*Dn) V)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*B) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) M)
    (pass : Γ ⊢[PRAAx] passRows q d J ks c B)
    (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] twistRows q d J kt (circlePoint c μ r z) B M ⋏
      factorsApart (twistedRoots q d J kt) (circlePoint c μ r z) one (twistedSep q d J B) ⋏
      bounded (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt))
        (circlePoint c μ r z)) (succ (count q)*(two*M*B+one)) one :=
  disk_twisted q d J ks kt v c μ r U V Pn Pd B M Dn _ hq hd hpar hc hv hk h550 small hcc hcp hPd hV
    hμ fit hB hDn reach space stage hM pass (circle_point r z hz)

/-! ### The certificate from the rows -/

/-- One row gives one row of the certificate with `4·B`: `|C_{o,ks}(w)| ≥ 1/B` is
`|C_{o,ks}(w)| ≥ 4/(4·B)`. -/
theorem pass_row_of_row (q d J ks w B M o : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (row : Γ ⊢[PRAAx] twistRow q d J ks w B M o) : Γ ⊢[PRAAx] passRow q d J ks w (num 4*B) o :=
  lower_mono _ one B (num 4) (num 4*B) hB (by ipra_pos) row.andE₁ (by ipra_le!)

/-- **The rows at a point give the certificate there with `4·B`.** -/
theorem pass_of_rows (q d J ks w B M : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (rows : Γ ⊢[PRAAx] twistRows q d J ks w B M) :
    Γ ⊢[PRAAx] passRows q d J ks w (num 4*B) := by
  unfold passRows
  ipra_enter [ho] with [hB, rows] using [subst_twistRows, GeneratedExponentTables.subst_count,
    PTm.subst_num]
  exact pass_row_of_row _ _ _ _ _ _ _ (var 0) hB (twist_row_at _ _ _ _ _ _ _ (var 0) rows ho)

#print axioms fine_inner_disk
#print axioms twisted_gap
#print axioms near_twisted
#print axioms disk_twisted
#print axioms circle_twisted
#print axioms pass_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CircleDataTwisted
