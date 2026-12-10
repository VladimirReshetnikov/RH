import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartRegular
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelReal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightLinks

/-!
# The sign and the size of the factor of the reference model at a real point

Notation of `ReferenceModelAlgebra`: `factor f s = (1/f)·((1/s)·(1/(1 − s))) = 1/(f·s·(1 − s))`,
the coefficient `c(s)` with which the untwisted root sum enters the model with the sign `−`
(`LastCentreModel.chart_model_split`). `positive q` is "`q` is a nonnegative real"
(`GaussianPositiveRealArithmetic.positive`: imaginary part zero, real part `≥ 0`).

## The sign of the factor on the real axis

For `f > 0` the factor is a real number at real `s ≠ 0, 1`, with the sign of `s·(1 − s)`:

* positive on the WHOLE open interval `0 < s < 1` (`factor_positive`): there is no sub-interval of
  `(0, 1)` on which the sign fails; in particular it holds on `[1/4, 1)` and on `[1/2, 1)`;
* negative for real `s > 1` (`factor_negative_right`: `−c(s)` is a nonnegative real there): the
  sign changes at the pole `s = 1`. (For real `s < 0` the factor is negative as well; that
  half-line is not treated here.)

So `weightPos` of `PositivityBoundCentre.centre_upper` holds exactly as long as the centre stays
strictly between the two poles `0` and `1` of the factor, and the hypotheses below say that:
`s` and `1 − s` nonnegative reals, both bounded away from zero.

## Results (arbitrary terms, arbitrary context)

A real point: `s` canonical, `s` and `1 − s` nonnegative reals, `|s| ≥ e₀/F₀`, `|s − 1| ≥ e₁/F₁`.
The number `f`: canonical, nonnegative real, `fl/fv ≤ |f| ≤ fn/fd`.

* `factor_positive`: `c(s)` is a nonnegative real;
* `factor_lower_real`: `|c(s)| ≥ fd/fn` (from `|s| ≤ 1`, `|1 − s| ≤ 1`; independent of the
  separations, which enter only through `s ≠ 0`, `s ≠ 1`);
* `factor_negative_right`: for `s − 1` a nonnegative real with `|s − 1| ≥ e₁/F₁`, `−c(s)` is a
  nonnegative real;
* `lower_of_native`, `bounded_of_native`, `positive_of_native`: lower bound, upper bound and
  sign of a Gaussian rational with a representation `S/D`, `S` a natural number;
* the two forms of the number of characters as a Gaussian rational,
  `StandardGaussianFiniteFolds.naturalPoint t` (the form of `KappaLinkBound.kappa_bound`) and
  `GaussianRationalNaturalScale.naturalPoint t` (the form of `ReferenceModelReal`): canonical,
  nonnegative real, `|f| ≥ t/1`, `|f| ≤ t/1` (`standard_natural_*`, `scaled_natural_*`).

Not proved here: the sharper lower bound `|c(s)| ≥ 4·fd/fn` (from `s·(1 − s) ≤ 1/4`); the sign for
real `s < 0`; the hypotheses on `s` and `f` displayed in the signatures.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartFactor

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (native)
open GaussianRationalHorner (canonical represents qmul ofGaussian_canonical ofGaussian_represents)
open GaussianRationalMetric (qsub qnegative qsub_canonical bounded bounded_of_cleared)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation
  reciprocal_identity_of_lower)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply
  positive_from_representation positive_natural)
open JoinNoGoOrder (native_norm)
open ReferenceModelAlgebra (factor lower_reflect reciprocal_reflect)
open ReferenceModelReal (positive_reciprocal unit_interval natural_point_bounded)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Gaussian rationals with a natural representation -/

/-- `|x| ≥ A/B` for `x = S/D`, `S` a natural number, from `A·D ≤ B·S`. -/
theorem lower_of_native (x S D A B : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] represents x (native (ZT.ofNat S)) D)
    (h : Γ ⊢[PRAAx] le (A*D) (B*S)) : Γ ⊢[PRAAx] lower x A B :=
  lower_from_representation x _ D A B hD hB hr
    (le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (B*S)*(B*S) ≐ B*B*(S*S)).eqTrans
      (congrMul (.eqRefl _) (native_norm S)).eqSymm) (Common.mul_le_mul h h))

/-- `|x| ≤ A/B` for `x = S/D`, `S` a natural number, from `B·S ≤ A·D`. -/
theorem bounded_of_native (x S D A B : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] represents x (native (ZT.ofNat S)) D)
    (h : Γ ⊢[PRAAx] le (B*S) (A*D)) : Γ ⊢[PRAAx] bounded x A B :=
  bounded_of_cleared x _ D A B hD hB hr
    (le_congr ((by ipra_ring : Γ ⊢[PRAAx] (B*S)*(B*S) ≐ (B*B)*(S*S)).eqTrans
      (congrMul (.eqRefl _) (native_norm S)).eqSymm) (by ipra_ring) (Common.mul_le_mul h h))

/-- A canonical Gaussian rational `S/D`, `S` a natural number, is a nonnegative real. -/
theorem positive_of_native (x S D : PTm n) (hc : Γ ⊢[PRAAx] canonical x)
    (hD : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] represents x (native (ZT.ofNat S)) D) :
    Γ ⊢[PRAAx] positive x := positive_from_representation x S D hc hD hr

/-! ### The number of characters as a Gaussian rational -/

theorem standard_natural_represents (t : PTm n) :
    Γ ⊢[PRAAx] represents (StandardGaussianFiniteFolds.naturalPoint t) (native (ZT.ofNat t)) one :=
  ofGaussian_represents _ one (le_refl one)

theorem standard_natural_canonical (t : PTm n) :
    Γ ⊢[PRAAx] canonical (StandardGaussianFiniteFolds.naturalPoint t) :=
  ofGaussian_canonical _ _ (le_refl one)

theorem standard_natural_positive (t : PTm n) :
    Γ ⊢[PRAAx] positive (StandardGaussianFiniteFolds.naturalPoint t) :=
  positive_of_native _ t one (standard_natural_canonical t) (le_refl one)
    (standard_natural_represents t)

/-- `|t| ≥ t/1`. -/
theorem standard_natural_lower (t : PTm n) :
    Γ ⊢[PRAAx] lower (StandardGaussianFiniteFolds.naturalPoint t) t one :=
  lower_of_native _ t one t one (le_refl one) (le_refl one) (standard_natural_represents t)
    (le_of_eq_add (d := zero) (by ipra_ring))

/-- `|t| ≤ t/1`. -/
theorem standard_natural_bounded (t : PTm n) :
    Γ ⊢[PRAAx] bounded (StandardGaussianFiniteFolds.naturalPoint t) t one :=
  bounded_of_native _ t one t one (le_refl one) (le_refl one) (standard_natural_represents t)
    (le_of_eq_add (d := zero) (by ipra_ring))

theorem scaled_natural_canonical (t : PTm n) :
    Γ ⊢[PRAAx] canonical (GaussianRationalNaturalScale.naturalPoint t) :=
  ofGaussian_canonical _ _ (le_refl one)

theorem scaled_natural_positive (t : PTm n) :
    Γ ⊢[PRAAx] positive (GaussianRationalNaturalScale.naturalPoint t) := positive_natural t

/-- `|t| ≥ t/1`. -/
theorem scaled_natural_lower (t : PTm n) :
    Γ ⊢[PRAAx] lower (GaussianRationalNaturalScale.naturalPoint t) t one :=
  RealSignTest.natural_point_lower t

/-- `|t| ≤ t/1`. -/
theorem scaled_natural_bounded (t : PTm n) :
    Γ ⊢[PRAAx] bounded (GaussianRationalNaturalScale.naturalPoint t) t one :=
  natural_point_bounded t

/-! ### The factor at a real point of `(0, 1)` -/

/-- **The factor is a nonnegative real at every real point strictly between `0` and `1`**, for a
positive real `f`. -/
theorem factor_positive (f s fl fv e0 F0 e1 F1 : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hfc : Γ ⊢[PRAAx] canonical f) (pf : Γ ⊢[PRAAx] positive f)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (hsc : Γ ⊢[PRAAx] canonical s) (px : Γ ⊢[PRAAx] positive s)
    (l0 : Γ ⊢[PRAAx] lower s e0 F0) (p1 : Γ ⊢[PRAAx] positive (qsub qone s))
    (l1 : Γ ⊢[PRAAx] lower (qsub s qone) e1 F1) :
    Γ ⊢[PRAAx] positive (factor f s) :=
  positive_multiply _ _ (positive_reciprocal f fl fv hfc pf hfl hfv lf)
    (positive_multiply _ _ (positive_reciprocal s e0 F0 hsc px he0 hF0 l0)
      (positive_reciprocal (qsub qone s) e1 F1 (qsub_canonical qone s) p1 he1 hF1
        (lower_reflect s qone e1 F1 l1)))

/-- **The lower bound of the factor at a real point of `(0, 1)`**: `|c(s)| ≥ fd/fn` for
`|f| ≤ fn/fd`. -/
theorem factor_lower_real (f s fl fv e0 F0 e1 F1 fn fd : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (uf : Γ ⊢[PRAAx] bounded f fn fd)
    (hsc : Γ ⊢[PRAAx] canonical s) (px : Γ ⊢[PRAAx] positive s)
    (l0 : Γ ⊢[PRAAx] lower s e0 F0) (p1 : Γ ⊢[PRAAx] positive (qsub qone s))
    (l1 : Γ ⊢[PRAAx] lower (qsub s qone) e1 F1) :
    Γ ⊢[PRAAx] lower (factor f s) fd fn :=
  have ⟨bx, b1⟩ := unit_interval s hsc px p1
  lower_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (ExplicitPartRegular.factor_lower f s fl fv e0 F0 e1 F1 fn fd one one one one hfl hfv he0 hF0
      he1 hF1 hfn hfd (le_refl one) (le_refl one) (le_refl one) (le_refl one) lf l0 l1 uf bx b1)

/-! ### The sign to the right of the pole `s = 1` -/

private theorem negative_factor_form (a u v : PTm n) :
    Γ ⊢[PRAAx] qnegative (qmul a (qmul u (qnegative v))) ≐ qmul a (qmul u v) := by
  ipra_gauss_eq

/-- **The factor is a nonpositive real at every real point right of `1`**: `−c(s)` is a
nonnegative real for `s − 1 > 0`. The sign of the factor changes at the pole `s = 1`. -/
theorem factor_negative_right (f s fl fv e0 F0 e1 F1 : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hfc : Γ ⊢[PRAAx] canonical f) (pf : Γ ⊢[PRAAx] positive f)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (hsc : Γ ⊢[PRAAx] canonical s) (px : Γ ⊢[PRAAx] positive s)
    (l0 : Γ ⊢[PRAAx] lower s e0 F0) (p1 : Γ ⊢[PRAAx] positive (qsub s qone))
    (l1 : Γ ⊢[PRAAx] lower (qsub s qone) e1 F1) :
    Γ ⊢[PRAAx] positive (qnegative (factor f s)) :=
  have refl := reciprocal_reflect s (reciprocal_identity_of_lower _ e1 F1 he1 hF1 l1)
    (reciprocal_identity_of_lower _ e1 F1 he1 hF1 (lower_reflect s qone e1 F1 l1))
  positive_congr
    ((negative_factor_form (reciprocal f) (reciprocal s) (reciprocal (qsub s qone))).eqSymm.eqTrans
      (RationalGaussianEmbedding.negative_congr
        (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) refl.eqSymm))))
    (positive_multiply _ _ (positive_reciprocal f fl fv hfc pf hfl hfv lf)
      (positive_multiply _ _ (positive_reciprocal s e0 F0 hsc px he0 hF0 l0)
        (positive_reciprocal (qsub s qone) e1 F1 (qsub_canonical s qone) p1 he1 hF1 l1)))

#print axioms lower_of_native
#print axioms bounded_of_native
#print axioms standard_natural_positive
#print axioms standard_natural_lower
#print axioms standard_natural_bounded
#print axioms factor_positive
#print axioms factor_lower_real
#print axioms factor_negative_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartFactor
