import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelAlgebra
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalReciprocalLower
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-!
# The explicit part of the reference model: bounds from the separations from its poles

Notation of `ReferenceModelAlgebra`:

    `regular K b κ f s = K/(s − b) + 1/(f·s·(s − 1)) + κ/(s − 1)`,
    `factor f s = 1/(f·s·(1 − s))`.

The poles of `regular` are `s = b`, `s = 0`, `s = 1`; the poles of `factor` are `s = 0`, `s = 1`.
The bounds of this module use the moduli only: the point `s` is an arbitrary Gaussian rational
(not necessarily real), `f` an arbitrary Gaussian rational with `|f| ≥ fl/fv`.

Data: `|K| ≤ Kn/Kd`, `|κ| ≤ kn/kd`, `|f| ≥ fl/fv`, and the three separations

    `|s| ≥ e₀/F₀`,   `|s − 1| ≥ e₁/F₁`,   `|s − b| ≥ e_b/F_b`.

## Results (arbitrary terms, arbitrary context)

* `regular_bounded`: `|regular K b κ f s| ≤ regularNum/regularDen`, the fraction

      `Kn·F_b/(Kd·e_b) + fv·F₀·F₁/(fl·e₀·e₁) + kn·F₁/(kd·e₁)`

  written over the common denominator `regularDen = (Kd·e_b)·(fl·(e₀·e₁))·(kd·e₁)`;
* `regular_bounded_uniform`: all three separations equal to `e/F`:

      `|regular K b κ f s| ≤ F·((Kn·kd + kn·Kd)·fl·e + fv·Kd·kd·F)/(Kd·kd·fl·e·e)`,

  that is `(Kn/Kd + kn/kd)·(F/e) + (fv/fl)·(F/e)²`;
* `factor_bounded`: `|factor f s| ≤ fv·F₀·F₁/(fl·e₀·e₁)`;
* `factor_lower`: `|factor f s| ≥ fd·D₀·D₁/(fn·N₀·N₁)` from the upper bounds `|f| ≤ fn/fd`,
  `|s| ≤ N₀/D₀`, `|1 − s| ≤ N₁/D₁` and the three lower bounds (used only for `f ≠ 0`, `s ≠ 0`,
  `s ≠ 1`).

Not proved here (explicit hypotheses): the bounds of `K`, `κ`, `f` and the separations displayed
in the signatures; positivity `1 ≤ ·` of the numerators and denominators of the lower bounds and
of the denominators of the upper bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartRegular

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReciprocal (reciprocal qone bounded_product bounded_sum)
open GaussianRationalLowerBounds (lower product_lower inverse_bound norm_positive)
open GaussianRationalReciprocalLower (inverse_lower)
open ReferenceModelAlgebra (factor regular lower_reflect)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of the bound of the regular part over `regularDen`. -/
abbrev regularNum (Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb : PTm n) : PTm n :=
  ((Kn*Fb)*(fl*(e0*e1))+(fv*(F0*F1))*(Kd*eb))*(kd*e1)+(kn*F1)*((Kd*eb)*(fl*(e0*e1)))

/-- The common denominator `(Kd·e_b)·(fl·(e₀·e₁))·(kd·e₁)` of the bound of the regular part. -/
abbrev regularDen (Kd kd fl e0 e1 eb : PTm n) : PTm n := ((Kd*eb)*(fl*(e0*e1)))*(kd*e1)

theorem regular_den_positive (Kd kd fl e0 e1 eb : PTm n) (hKd : Γ ⊢[PRAAx] le one Kd)
    (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl) (he0 : Γ ⊢[PRAAx] le one e0)
    (he1 : Γ ⊢[PRAAx] le one e1) (heb : Γ ⊢[PRAAx] le one eb) :
    Γ ⊢[PRAAx] le one (regularDen Kd kd fl e0 e1 eb) :=
  positive_product _ _
    (positive_product _ _ (positive_product _ _ hKd heb)
      (positive_product _ _ hfl (positive_product _ _ he0 he1)))
    (positive_product _ _ hkd he1)

/-- **The upper bound of the factor from the separations**: `|c(s)| ≤ fv·F₀·F₁/(fl·e₀·e₁)`. -/
theorem factor_bounded (f s fl fv e0 F0 e1 F1 : PTm n) (hfl : Γ ⊢[PRAAx] le one fl)
    (hfv : Γ ⊢[PRAAx] le one fv) (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (l0 : Γ ⊢[PRAAx] lower s e0 F0)
    (l1 : Γ ⊢[PRAAx] lower (qsub s qone) e1 F1) :
    Γ ⊢[PRAAx] bounded (factor f s) (fv*(F0*F1)) (fl*(e0*e1)) :=
  bounded_product _ _ _ _ _ _ hfl (positive_product _ _ he0 he1)
    (inverse_bound f fl fv hfl hfv lf)
    (bounded_product _ _ _ _ _ _ he0 he1 (inverse_bound s e0 F0 he0 hF0 l0)
      (inverse_bound (qsub qone s) e1 F1 he1 hF1 (lower_reflect s qone e1 F1 l1)))

/-- **The lower bound of the factor from upper bounds of `f`, `s`, `1 − s`**:
`|c(s)| ≥ fd·D₀·D₁/(fn·N₀·N₁)`. The three lower bounds are used only for `f ≠ 0`, `s ≠ 0`,
`s ≠ 1`. -/
theorem factor_lower (f s fl fv e0 F0 e1 F1 fn fd N0 D0 N1 D1 : PTm n)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (hfn : Γ ⊢[PRAAx] le one fn) (hfd : Γ ⊢[PRAAx] le one fd)
    (hN0 : Γ ⊢[PRAAx] le one N0) (hD0 : Γ ⊢[PRAAx] le one D0)
    (hN1 : Γ ⊢[PRAAx] le one N1) (hD1 : Γ ⊢[PRAAx] le one D1)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (l0 : Γ ⊢[PRAAx] lower s e0 F0)
    (l1 : Γ ⊢[PRAAx] lower (qsub s qone) e1 F1)
    (uf : Γ ⊢[PRAAx] bounded f fn fd) (u0 : Γ ⊢[PRAAx] bounded s N0 D0)
    (u1 : Γ ⊢[PRAAx] bounded (qsub qone s) N1 D1) :
    Γ ⊢[PRAAx] lower (factor f s) (fd*(D0*D1)) (fn*(N0*N1)) :=
  product_lower _ _ _ _ _ _ hfn (positive_product _ _ hN0 hN1)
    (inverse_lower f fn fd hfn hfd (norm_positive f fl fv hfl hfv lf) uf)
    (product_lower _ _ _ _ _ _ hN0 hN1
      (inverse_lower s N0 D0 hN0 hD0 (norm_positive s e0 F0 he0 hF0 l0) u0)
      (inverse_lower (qsub qone s) N1 D1 hN1 hD1
        (norm_positive _ e1 F1 he1 hF1 (lower_reflect s qone e1 F1 l1)) u1))

/-- **The bound of the regular part from the separations from its three poles.**
`|C(s)| ≤ Kn·F_b/(Kd·e_b) + fv·F₀·F₁/(fl·e₀·e₁) + kn·F₁/(kd·e₁)`. -/
theorem regular_bounded (K b κ f s Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb : PTm n)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (l0 : Γ ⊢[PRAAx] lower s e0 F0)
    (l1 : Γ ⊢[PRAAx] lower (qsub s qone) e1 F1) (lb : Γ ⊢[PRAAx] lower (qsub s b) eb Fb)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκ : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] bounded (regular K b κ f s) (regularNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb)
      (regularDen Kd kd fl e0 e1 eb) :=
  have h01 : Γ ⊢[PRAAx] le one (e0*e1) := positive_product _ _ he0 he1
  have hf01 : Γ ⊢[PRAAx] le one (fl*(e0*e1)) := positive_product _ _ hfl h01
  have hKb : Γ ⊢[PRAAx] le one (Kd*eb) := positive_product _ _ hKd heb
  have um := inverse_bound (qsub s qone) e1 F1 he1 hF1 l1
  bounded_sum _ _ _ _ _ _ (positive_product _ _ hKb hf01) (positive_product _ _ hkd he1)
    (bounded_sum _ _ _ _ _ _ hKb hf01
      (bounded_product _ _ _ _ _ _ hKd heb hK (inverse_bound (qsub s b) eb Fb heb hFb lb))
      (bounded_product _ _ _ _ _ _ hfl h01 (inverse_bound f fl fv hfl hfv lf)
        (bounded_product _ _ _ _ _ _ he0 he1 (inverse_bound s e0 F0 he0 hF0 l0) um)))
    (bounded_product _ _ _ _ _ _ hkd he1 hκ um)

/-- **The bound of the regular part with one separation `e/F` from all three poles.**
`|C(s)| ≤ (Kn/Kd + kn/kd)·(F/e) + (fv/fl)·(F/e)²`. -/
theorem regular_bounded_uniform (K b κ f s Kn Kd kn kd fl fv e F : PTm n)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (lf : Γ ⊢[PRAAx] lower f fl fv) (l0 : Γ ⊢[PRAAx] lower s e F)
    (l1 : Γ ⊢[PRAAx] lower (qsub s qone) e F) (lb : Γ ⊢[PRAAx] lower (qsub s b) e F)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκ : Γ ⊢[PRAAx] bounded κ kn kd) :
    Γ ⊢[PRAAx] bounded (regular K b κ f s) (F*((Kn*kd+kn*Kd)*fl*e+fv*(Kd*kd)*F))
      (Kd*kd*fl*(e*e)) :=
  bounded_radius_mono _ _ _ _ _ (regular_den_positive Kd kd fl e e e hKd hkd hfl he he he)
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hKd hkd) hfl)
      (positive_product _ _ he he))
    (le_of_eq_add (d := zero) (by ipra_ring))
    (regular_bounded K b κ f s Kn Kd kn kd fl fv e F e F e F hKd hkd hfl hfv he hF he hF he hF
      lf l0 l1 lb hK hκ)

#print axioms factor_bounded
#print axioms factor_lower
#print axioms regular_bounded
#print axioms regular_bounded_uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ExplicitPartRegular
