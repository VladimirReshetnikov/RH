import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCentreBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartCentre

/-!
# The two-sided bound at a centre off the real axis with the explicit part discharged

Notation of `VerticalCentreBound` and `ExplicitPartCentre`: `s = c − r0` is the point of the plane
with the chart coordinate `c`, `C = regular K (rb − r0) κ f s`, `k = factor f s = 1/(f·s·(1 − s))`.
The two hypotheses `explicitPart`, `weightLower` of `VerticalCentreBound.centre_two_sided` are
derived from moduli only; `c` is an arbitrary canonical Gaussian rational.

Data: `fl/fv ≤ |f| ≤ fn/fd`, `|κ| ≤ kn/kd`, `|K| ≤ Mw` (the third part of `polarBounds`), the
separations `e/F` of `c` from `r0`, `rb` (parts of `polarApart`) and from `chartOne r0` (`far1`),
and the upper bounds `|c − r0| ≤ N₀/D₀`, `|1 − (c − r0)| ≤ N₁/D₁`.

## The explicit constants

    `Bc = explicitNum/explicitDen = F·((Mw·kd + kn)·fl·e + fv·kd·F)/(kd·fl·e·e)`
        `= (Mw + kn/kd)·(F/e) + (fv/fl)·(F/e)²`          (`ExplicitPartCentre.centre_regular_far`),
    `kl/kv = weightNum/weightDen = fd·D₀·D₁/(fn·N₀·N₁)`   (`ExplicitPartRegular.factor_lower`).

## Results (arbitrary terms, arbitrary context)

* `centre_explicit_bounded`: `|C| ≤ explicitNum/explicitDen` at any centre with the separations;
* `centre_factor_lower`: `|k| ≥ weightNum/weightDen` at any centre with the separations and the two
  upper bounds;
* `reflect_bounded`: `|s| ≤ N₀/D₀` gives `|1 − s| ≤ (D₀ + N₀)/D₀`;
* `centre_two_sided_explicit`: **`centre_two_sided` with `explicitPart` and `weightLower`
  discharged:**

      `|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·fn·N₀·N₁/(fd·D₀·D₁)`;

* `centre_two_sided_disc`: the same with `|1 − (c − r0)|` bounded through `reflect_bounded`
  (`N₁/D₁ = (D₀ + N₀)/D₀`): the only hypotheses on the position of the centre are the separations
  and `|c − r0| ≤ N₀/D₀`.

Against `PositivityBoundCentre.centre_upper_real`: dropped `px`, `p1` (`s`, `1 − s` nonnegative
reals), the special form `f = naturalPoint Q`, and the lower bounds `lx`, `l1`, `lb` in the plane
(replaced by the parts of `polarApart` and `far1`, which `centre_upper_real` assumes as well); added
the upper bounds `u0`, `u1` of `|c − r0|`, `|1 − (c − r0)|` and `uf` of `|f|`: off the axis the
lower bound of `|k|` is not a consequence of `0 < s < 1`.

Not proved here (explicit hypotheses): every hypothesis of `centre_two_sided` other than
`explicitPart`, `weightLower`, `1 ≤ kl`, `1 ≤ kv`, `1 ≤ Bcd`; the bounds `lf`, `uf` of `f`, `hκb`
of `κ`; `u0`, `u1`; positivity of the constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal qone bound_congr bounded_difference qone_bounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean factor regular)
open AnchorGermTable (anchorGerm)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open ExplicitPartCentre (centre_regular_far centre_one_lower polar_bound_K)
open VerticalBoundAbstract (twoSidedNum twoSidedDen)
open VerticalCentreBound (centre_two_sided)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the bound `(Mw + kn/kd)·(F/e) + (fv/fl)·(F/e)²` of the regular part. -/
abbrev explicitNum (Mw kn kd fl fv e F : PTm n) : PTm n := F*((Mw*kd+kn*one)*fl*e+fv*(one*kd)*F)

/-- The denominator `kd·fl·e·e` of the bound of the regular part. -/
abbrev explicitDen (kd fl e : PTm n) : PTm n := one*kd*fl*(e*e)

/-- The numerator of the lower bound `fd·D₀·D₁/(fn·N₀·N₁)` of the factor. -/
abbrev weightNum (fd D0 D1 : PTm n) : PTm n := fd*(D0*D1)

/-- The denominator of the lower bound of the factor. -/
abbrev weightDen (fn N0 N1 : PTm n) : PTm n := fn*(N0*N1)

theorem explicit_den_positive (kd fl e : PTm n) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le one (explicitDen kd fl e) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _ (le_refl one) hkd) hfl)
    (positive_product _ _ he he)

/-- **The regular part at any centre with the separations `e/F`**, `|K| ≤ Mw` from `polarBounds`. -/
theorem centre_explicit_bounded (K rb q0 κ f r0 Ru Wu Rt Wt c Mw kn kd fl fv e F : PTm n)
    (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    (hκb : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] bounded (regular K (qsub rb r0) κ f (qsub c r0))
      (explicitNum Mw kn kd fl fv e F) (explicitDen kd fl e) :=
  centre_regular_far K rb κ f r0 Ru Rt c Mw one kn kd fl fv e F (le_refl one) hkd hfl hfv he hF lf
    far far1 (polar_bound_K K q0 Ru Wu Rt Wt Mw bnd) hκb

/-- **The lower bound of the factor at any centre**: `|k| ≥ fd·D₀·D₁/(fn·N₀·N₁)` from
`|f| ≤ fn/fd`, `|c − r0| ≤ N₀/D₀`, `|1 − (c − r0)| ≤ N₁/D₁` (the separations are used only for
`f ≠ 0`, `c ≠ r0`, `c ≠ chartOne r0`). -/
theorem centre_factor_lower (f rb r0 Ru Rt c fl fv e F fn fd N0 D0 N1 D1 : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hN0 : Γ ⊢[PRAAx] le one N0) (hD0 : Γ ⊢[PRAAx] le one D0)
    (hN1 : Γ ⊢[PRAAx] le one N1) (hD1 : Γ ⊢[PRAAx] le one D1)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    (u0 : Γ ⊢[PRAAx] bounded (qsub c r0) N0 D0)
    (u1 : Γ ⊢[PRAAx] bounded (qsub qone (qsub c r0)) N1 D1) :
    Γ ⊢[PRAAx] lower (factor f (qsub c r0)) (weightNum fd D0 D1) (weightDen fn N0 N1) :=
  ExplicitPartRegular.factor_lower f (qsub c r0) fl fv e F e F fn fd N0 D0 N1 D1 hfl hfv he hF he
    hF hfn hfd hN0 hD0 hN1 hD1 lf far.andE₂.andE₂.andE₂ (centre_one_lower c r0 e F far1) uf u0 u1

/-- `|s| ≤ N₀/D₀` gives `|1 − s| ≤ (D₀ + N₀)/D₀`. -/
theorem reflect_bounded (s N0 D0 : PTm n) (hD0 : Γ ⊢[PRAAx] le one D0)
    (u0 : Γ ⊢[PRAAx] bounded s N0 D0) : Γ ⊢[PRAAx] bounded (qsub qone s) (D0+N0) D0 :=
  bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (bounded_difference qone s one one N0 D0 (le_refl one) hD0 qone_bounded u0)

/-- **The two-sided bound at a centre off the real axis, the explicit part discharged.**
`|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·fn·N₀·N₁/(fd·D₀·D₁)`,
`Bc = (Mw + kn/kd)·(F/e) + (fv/fl)·(F/e)²`. -/
theorem centre_two_sided_explicit (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd Btn Btd : PTm n)
    (kn kd fl fv fn fd N0 D0 N1 D1 : PTm n)
    -- the continuation
    (hBw : Γ ⊢[PRAAx] le one Bwd)
    (window : Γ ⊢[PRAAx] bounded W Bwn Bwd)
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`: moduli only
    (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hN0 : Γ ⊢[PRAAx] le one N0) (hD0 : Γ ⊢[PRAAx] le one D0)
    (hN1 : Γ ⊢[PRAAx] le one N1) (hD1 : Γ ⊢[PRAAx] le one D1)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd)
    (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    (u0 : Γ ⊢[PRAAx] bounded (qsub c r0) N0 D0)
    (u1 : Γ ⊢[PRAAx] bounded (qsub qone (qsub c r0)) N1 D1)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c)
      (twoSidedNum Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
        (e*pw J (succ d)) (weightNum fd D0 D1) (weightDen fn N0 N1)
        (explicitNum Mw kn kd fl fv e F) (explicitDen kd fl e) Btn Btd)
      (twoSidedDen Bwd E1d ll Bpd Bmd (e*pw J (succ d)) (weightNum fd D0 D1)
        (explicitDen kd fl e) Btd) :=
  centre_two_sided W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm e F Mw J Bwn Bwd E1n E1d ll ld
    Bpn Bpd Bmn Bmd (weightNum fd D0 D1) (weightDen fn N0 N1) (explicitNum Mw kn kd fl fv e F)
    (explicitDen kd fl e) Btn Btd hBw window agree hE1 hBp hBm headPos headNeg hll hld lamLower he
    hF hJ hc far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1
    (positive_product _ _ hfd (positive_product _ _ hD0 hD1))
    (positive_product _ _ hfn (positive_product _ _ hN0 hN1))
    (explicit_den_positive kd fl e hkd hfl he)
    (centre_explicit_bounded K rb q0 κ f r0 Ru Wu Rt Wt c Mw kn kd fl fv e F hkd hfl hfv he hF lf
      far far1 bnd hκb)
    (centre_factor_lower f rb r0 Ru Rt c fl fv e F fn fd N0 D0 N1 D1 hfl hfv he hF hfn hfd hN0 hD0
      hN1 hD1 lf uf far far1 u0 u1)
    hBt twisted

/-- **The same with the centre in a disc `|c − r0| ≤ N₀/D₀`**: `|1 − (c − r0)| ≤ (D₀ + N₀)/D₀`,
so `kv/kl = fn·N₀·(D₀ + N₀)/(fd·D₀·D₀)`. -/
theorem centre_two_sided_disc (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd Btn Btd : PTm n)
    (kn kd fl fv fn fd N0 D0 : PTm n)
    -- the continuation
    (hBw : Γ ⊢[PRAAx] le one Bwd)
    (window : Γ ⊢[PRAAx] bounded W Bwn Bwd)
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`: moduli only
    (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hN0 : Γ ⊢[PRAAx] le one N0) (hD0 : Γ ⊢[PRAAx] le one D0)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd)
    (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    (u0 : Γ ⊢[PRAAx] bounded (qsub c r0) N0 D0)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c)
      (twoSidedNum Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
        (e*pw J (succ d)) (weightNum fd D0 D0) (weightDen fn N0 (D0+N0))
        (explicitNum Mw kn kd fl fv e F) (explicitDen kd fl e) Btn Btd)
      (twoSidedDen Bwd E1d ll Bpd Bmd (e*pw J (succ d)) (weightNum fd D0 D0)
        (explicitDen kd fl e) Btd) :=
  centre_two_sided_explicit W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm e F Mw J Bwn Bwd E1n
    E1d ll ld Bpn Bpd Bmn Bmd Btn Btd kn kd fl fv fn fd N0 D0 (D0+N0) D0 hBw window agree hE1 hBp
    hBm headPos headNeg hll hld lamLower he hF hJ hc far bnd hq0 hκ hWu hWt farU0 farU1 farT0 farT1
    far1 hkd hfl hfv hfn hfd hN0 hD0 (le_trans hD0 (le_add_right D0 N0)) hD0 lf uf hκb u0
    (reflect_bounded (qsub c r0) N0 D0 hD0 u0) hBt twisted

#print axioms centre_explicit_bounded
#print axioms centre_factor_lower
#print axioms reflect_bounded
#print axioms centre_two_sided_explicit
#print axioms centre_two_sided_disc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreModel
