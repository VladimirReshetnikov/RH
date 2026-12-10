import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreModel

/-!
# The explicit part of the model at a centre of the chart

A centre `c` of the chart with origin `r0` (the chart coordinate of `s = 0`) is the point
`s = c − r0` of the plane; `chartOne r0 = r0 + 1` is the chart coordinate of `s = 1` and `rb` that
of the point `β = rb − r0`. The three hypotheses on the explicit part of
`PositivityBoundCentre.centre_upper`, `PositivityBoundHeaded.headed_centre_upper`,
`LastCentreSign.last_centre_sign_contradiction` are

* `explicitPart : bounded (regular K (rb − r0) κ f (c − r0)) Bcn Bcd`,
* `weightPos : positive (factor f (c − r0))`,
* `weightLower : lower (factor f (c − r0)) kl kv`

(and `weightUpper : bounded (factor f (c − r0)) ku kv` in `LastCentreSign`). They are derived here
from the separations of the centre in the chart, in the formats of those theorems:

    `far0 : lower (c − r0) e₀ F₀`            (the fourth part of `polarApart`),
    `far1 : lower (c − chartOne r0) e₁ F₁`   (the hypothesis `far1`),
    `farb : lower (c − rb) e_b F_b`          (the third part of `polarApart`).

## Results (arbitrary terms, arbitrary context)

* `centre_one_lower`, `centre_barrier_lower`: `|s − 1| ≥ e₁/F₁`, `|s − β| ≥ e_b/F_b` for
  `s = c − r0`, `β = rb − r0`;
* `centre_regular_bounded`: `explicitPart` with
  `Bcn/Bcd = regularNum/regularDen = Kn·F_b/(Kd·e_b) + fv·F₀·F₁/(fl·e₀·e₁) + kn·F₁/(kd·e₁)`
  (`ExplicitPartRegular`). **No hypothesis on the position of the centre beyond the three
  separations: the centre need not be real**;
* `centre_regular_far`: the same from `far : polarApart rb r0 Ru Rt c e F` and `far1` with the
  same `e/F`: `Bcn/Bcd = F·((Kn·kd + kn·Kd)·fl·e + fv·Kd·kd·F)/(Kd·kd·fl·e·e)`;
* `centre_weight_positive`: `weightPos`, for a positive real `f` and a REAL centre strictly between
  the two poles: `c − r0` and `1 − (c − r0)` nonnegative reals;
* `centre_weight_lower`: `weightLower` with `kl/kv = fd/fn` for `|f| ≤ fn/fd`, same centre;
* `centre_weight_upper`: `weightUpper` with `fv·F₀·F₁/(fl·e₀·e₁)` (any centre);
* `centre_reflect_positive`: `1 − (c − r0)` is a nonnegative real if `chartOne r0 − c` is.

The bound of `K` is the third part of `polarBounds K q0 Ru Wu Rt Wt Mw` (`Kn = Mw`, `Kd = 1`,
`polar_bound_K`). The bound of `κ` for the model's constant is
`KappaLinkBound.kappa_bound` (`kn = kappaCap q d J`, `kd = 1`).

Not proved here (explicit hypotheses): the separations `far0`, `far1`, `farb`; the bounds of `K`,
`κ`; `f` canonical, nonnegative real, `fl/fv ≤ |f| ≤ fn/fd`; for the two statements on the sign
and the lower bound of the factor, that `c − r0` and `1 − (c − r0)` are nonnegative reals.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartCentre

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (qsub qsub_canonical bounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianPositiveRealArithmetic (positive positive_congr)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (factor regular)
open PoleSumChart (polarApart polarBounds)
open ExplicitPartRegular (regularNum regularDen)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The separations in the coordinate of the plane -/

/-- `|s − 1| ≥ e/F` for `s = c − r0`, from the separation of `c` from `chartOne r0`. -/
theorem centre_one_lower (c r0 e F : PTm n)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F) :
    Γ ⊢[PRAAx] lower (qsub (qsub c r0) qone) e F :=
  lower_congr (by ipra_gauss_eq using [chartOne]) (.eqRefl _) (.eqRefl _) far1

/-- `|s − β| ≥ e/F` for `s = c − r0`, `β = rb − r0`, from the separation of `c` from `rb`. -/
theorem centre_barrier_lower (c r0 rb e F : PTm n) (farb : Γ ⊢[PRAAx] lower (qsub c rb) e F) :
    Γ ⊢[PRAAx] lower (qsub (qsub c r0) (qsub rb r0)) e F :=
  lower_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) farb

/-- `1 − (c − r0)` is a nonnegative real if `chartOne r0 − c` is. -/
theorem centre_reflect_positive (c r0 : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub (chartOne r0) c)) :
    Γ ⊢[PRAAx] positive (qsub qone (qsub c r0)) :=
  positive_congr (by ipra_gauss_eq using [chartOne]) h

/-- `|K| ≤ Mw/1` from `polarBounds`. -/
theorem polar_bound_K (K q0 Ru Wu Rt Wt Mw : PTm n)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw) : Γ ⊢[PRAAx] bounded K Mw one :=
  bnd.andE₂.andE₂.andE₁

/-! ### The regular part -/

/-- **`explicitPart` from the three separations of the centre.** -/
theorem centre_regular_bounded (K rb κ f r0 c Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb : PTm n)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1)
    (farb : Γ ⊢[PRAAx] lower (qsub c rb) eb Fb)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκ : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] bounded (regular K (qsub rb r0) κ f (qsub c r0))
      (regularNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb) (regularDen Kd kd fl e0 e1 eb) :=
  ExplicitPartRegular.regular_bounded K (qsub rb r0) κ f (qsub c r0) Kn Kd kn kd fl fv e0 F0 e1 F1
    eb Fb hKd hkd hfl hfv he0 hF0 he1 hF1 heb hFb lf far0 (centre_one_lower c r0 e1 F1 far1)
    (centre_barrier_lower c r0 rb eb Fb farb) hK hκ

/-- **`explicitPart` from `polarApart` and `far1`**, one separation `e/F`:
`|C(c − r0)| ≤ (Kn/Kd + kn/kd)·(F/e) + (fv/fl)·(F/e)²`. -/
theorem centre_regular_far (K rb κ f r0 Ru Rt c Kn Kd kn kd fl fv e F : PTm n)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκ : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] bounded (regular K (qsub rb r0) κ f (qsub c r0))
      (F*((Kn*kd+kn*Kd)*fl*e+fv*(Kd*kd)*F)) (Kd*kd*fl*(e*e)) :=
  ExplicitPartRegular.regular_bounded_uniform K (qsub rb r0) κ f (qsub c r0) Kn Kd kn kd fl fv e F
    hKd hkd hfl hfv he hF lf far.andE₂.andE₂.andE₂ (centre_one_lower c r0 e F far1)
    (centre_barrier_lower c r0 rb e F far.andE₂.andE₂.andE₁) hK hκ

/-! ### The factor -/

/-- **`weightPos` at a real centre strictly between the poles `0` and `1`.** -/
theorem centre_weight_positive (f r0 c fl fv e0 F0 e1 F1 : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hfc : Γ ⊢[PRAAx] canonical f) (pf : Γ ⊢[PRAAx] positive f)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (px : Γ ⊢[PRAAx] positive (qsub c r0)) (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (p1 : Γ ⊢[PRAAx] positive (qsub qone (qsub c r0)))
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1) :
    Γ ⊢[PRAAx] positive (factor f (qsub c r0)) :=
  ExplicitPartFactor.factor_positive f (qsub c r0) fl fv e0 F0 e1 F1 hfl hfv he0 hF0 he1 hF1 hfc pf
    lf (qsub_canonical c r0) px far0 p1 (centre_one_lower c r0 e1 F1 far1)

/-- **`weightLower` at a real centre strictly between the poles `0` and `1`**: `kl/kv = fd/fn`. -/
theorem centre_weight_lower (f r0 c fl fv e0 F0 e1 F1 fn fd : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd)
    (px : Γ ⊢[PRAAx] positive (qsub c r0)) (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (p1 : Γ ⊢[PRAAx] positive (qsub qone (qsub c r0)))
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1) :
    Γ ⊢[PRAAx] lower (factor f (qsub c r0)) fd fn :=
  ExplicitPartFactor.factor_lower_real f (qsub c r0) fl fv e0 F0 e1 F1 fn fd hfl hfv he0 hF0 he1 hF1
    hfn hfd lf uf (qsub_canonical c r0) px far0 p1 (centre_one_lower c r0 e1 F1 far1)

/-- **`weightUpper` from the two separations of the centre** (any centre):
`|c(c − r0)| ≤ fv·F₀·F₁/(fl·e₀·e₁)`. -/
theorem centre_weight_upper (f r0 c fl fv e0 F0 e1 F1 : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e1 F1) :
    Γ ⊢[PRAAx] bounded (factor f (qsub c r0)) (fv*(F0*F1)) (fl*(e0*e1)) :=
  ExplicitPartRegular.factor_bounded f (qsub c r0) fl fv e0 F0 e1 F1 hfl hfv he0 hF0 he1 hF1 lf
    far0 (centre_one_lower c r0 e1 F1 far1)

#print axioms centre_regular_bounded
#print axioms centre_regular_far
#print axioms centre_weight_positive
#print axioms centre_weight_lower
#print axioms centre_weight_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartCentre
