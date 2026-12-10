import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelReal

/-!
# The real sign test for the reference model

`RealSignTest.real_sign_contradiction` is stated for an abstract model
`C − c·(Σ_u 1/(x − r) − Σ_t 1/(x − r))` with hypotheses on `C` and `c`. This module instantiates
it by the model of the reference formula (`ReferenceModelAlgebra.referenceModel`):

    `Ψ(x) = K/(x − b) − (G(x)/x − κ)/(x − 1)`,  `G(x) = ((Σ_t − Σ_u)(x) − 1)/Q`,

at a real point `x` with `1/2 ≤ x`, `1 − x ≥ 1/m₂`, `|x − b| ≥ 1/m₁` (`b` is the point `β`), for a
natural number `Q ≥ 1` (the number `φ(q)`) and constants `|K| ≤ Kn`, `|κ| ≤ kn`. By
`ReferenceModelAlgebra.reference_model_split` the model is `C(x) − c(x)·(Σ_u − Σ_t)`, and by
`ReferenceModelReal` the factor `c(x) = 1/(Q·x(1 − x))` is nonnegative real with
`1/Q ≤ c(x) ≤ 2·m₂/Q` and `|C(x)| ≤ B₀/Q`, `B₀ = (Kn·m₁ + kn·m₂)·Q + 2·m₂`.

* `real_sign_of_reference`: every formula follows from
  (a) a nonnegative real window value `X`;
  (b) the agreement `|X − referenceModel K b κ Q Ru Rt x| ≤ ε/T`;
  (c) the separation of the other untwisted roots, `|x − Ru_i| ≥ D/E` for `i ≠ k`, the dominant
      term `1/(x − Ru_k)` nonnegative real of size at least `E`, and `|Σ_t 1/(x − r)| ≤ Bt/T`;
  (d) the budget `(ε·Q + B₀·T)·D + 2·m₂·N·E·T + 2·m₂·Bt·D < E·T·D`, `N = length Ru`; divided by
      `Q·T·D` it reads `ε/T + B₀/Q + (2·m₂/Q)·N·E/D + (2·m₂/Q)·Bt/T < E/Q`, that is
      `(E/Q)·(1 − 2·m₂·N/D) > ε/T + B₀/Q + (2·m₂/Q)·Bt/T`;
  and the hypotheses on `x` listed above.
* `real_sign_of_reference_at`: the same with the dominant term given by the equation
  `1/(x − Ru_k) ≐ naturalPoint E` (`x = Ru_k + 1/E`, as produced by `RealSignPoint.pole_at_point`).

Not proved here: (a), (b), (c), (d) and the hypotheses on `x`, `b`, `K`, `κ`; in particular the
positivity of the window, its agreement with the reference model at the real point, the bound of
the twisted sum, the separation, and the facts that `x` and `1 − x` are nonnegative real.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReferenceModelSign

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianPositiveRealArithmetic (positive positive_congr positive_natural)
open RealSignDominance (pole separated)
open RealSignTest (real_sign_contradiction natural_point_lower)
open ReferenceModelAlgebra (referenceModel factor regular reference_model_split_of_lower lower_reflect)
open ReferenceModelReal (factor_positive factor_upper factor_lower regular_bounded)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The real sign test for the reference model.** A nonnegative real window value `X` cannot
agree, at a real point `1/2 ≤ x < 1` just to the right of an untwisted real root `Ru_k`, with the
model `K/(x − b) − (G(x)/x − κ)/(x − 1)` of the reference formula. -/
theorem real_sign_of_reference (Ru Rt x k X K b κ Q Kn kn m₁ m₂ ε Bt T D E : PTm n) (φ : Fm PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (hxc : Γ ⊢[PRAAx] canonical x) (px : Γ ⊢[PRAAx] positive x)
    (lx : Γ ⊢[PRAAx] lower x one two) (p1 : Γ ⊢[PRAAx] positive (qsub qone x))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂)
    (lb : Γ ⊢[PRAAx] lower (qsub x b) one m₁)
    (hK : Γ ⊢[PRAAx] bounded K Kn one) (hκ : Γ ⊢[PRAAx] bounded κ kn one)
    (window : Γ ⊢[PRAAx] positive X)
    (agree : Γ ⊢[PRAAx] distanceBounded X (referenceModel K b κ (naturalPoint Q) Ru Rt x) ε T)
    (sep : Γ ⊢[PRAAx] separated Ru (length Ru) x k D E)
    (dominant : Γ ⊢[PRAAx] positive (pole Ru x k))
    (size : Γ ⊢[PRAAx] lower (pole Ru x k) E one)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt
      ((ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T)*D+two*m₂*(length Ru*E)*T+two*m₂*Bt*D) (E*(T*D))) :
    Γ ⊢[PRAAx] φ := by
  have hTQ : Γ ⊢[PRAAx] le one (T*Q) := positive_product T Q hT hQ
  have split := reference_model_split_of_lower K b κ (naturalPoint Q) Ru Rt x one m₂ (le_refl one)
    hm₂ (lower_reflect qone x one m₂ l1)
  have agree' := distance_radius_mono _ _ ε T (ε*Q) (T*Q) hT hTQ
    (le_of_eq_add (d := zero) (by ipra_ring))
    (distance_congr (.eqRefl X) split (.eqRefl ε) (.eqRefl T) agree)
  have regular' := bounded_radius_mono _ ((Kn*m₁+kn*m₂)*Q+two*m₂) Q
    (((Kn*m₁+kn*m₂)*Q+two*m₂)*T) (T*Q) hQ hTQ (le_of_eq_add (d := zero) (by ipra_ring))
    (regular_bounded K b κ Q x Kn kn m₁ m₂ hQ hm₁ hm₂ lx l1 lb hK hκ)
  have twisted' := bounded_radius_mono _ Bt T (Bt*Q) (T*Q) hT hTQ
    (le_of_eq_add (d := zero) (by ipra_ring)) twisted
  have budget' : Γ ⊢[PRAAx] lt
      ((ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T)*(Q*D)+two*m₂*(length Ru*E)*(T*Q)+two*m₂*(Bt*Q)*D)
      (one*E*((T*Q)*D)) :=
    lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_right hQ budget)
  exact real_sign_contradiction Ru Rt x k X (regular K b κ (naturalPoint Q) x)
    (factor (naturalPoint Q) x) (ε*Q) (((Kn*m₁+kn*m₂)*Q+two*m₂)*T) (Bt*Q) (T*Q) (two*m₂) one Q D E φ
    hTQ hQ hD hE hk window agree' regular'
    (factor_positive Q x m₂ hQ hm₂ hxc px lx p1 l1) (factor_upper Q x m₂ hQ hm₂ lx l1)
    (factor_lower Q x m₂ hQ hm₂ hxc px lx p1 l1) sep dominant size twisted' budget'

/-- **The real sign test for the reference model at `x = Ru_k + 1/E`.** The same, with the dominant
term given by the equation `1/(x − Ru_k) ≐ naturalPoint E`. -/
theorem real_sign_of_reference_at (Ru Rt x k X K b κ Q Kn kn m₁ m₂ ε Bt T D E : PTm n)
    (φ : Fm PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (hxc : Γ ⊢[PRAAx] canonical x) (px : Γ ⊢[PRAAx] positive x)
    (lx : Γ ⊢[PRAAx] lower x one two) (p1 : Γ ⊢[PRAAx] positive (qsub qone x))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂)
    (lb : Γ ⊢[PRAAx] lower (qsub x b) one m₁)
    (hK : Γ ⊢[PRAAx] bounded K Kn one) (hκ : Γ ⊢[PRAAx] bounded κ kn one)
    (window : Γ ⊢[PRAAx] positive X)
    (agree : Γ ⊢[PRAAx] distanceBounded X (referenceModel K b κ (naturalPoint Q) Ru Rt x) ε T)
    (sep : Γ ⊢[PRAAx] separated Ru (length Ru) x k D E)
    (hη : Γ ⊢[PRAAx] pole Ru x k ≐ naturalPoint E)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt
      ((ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T)*D+two*m₂*(length Ru*E)*T+two*m₂*Bt*D) (E*(T*D))) :
    Γ ⊢[PRAAx] φ :=
  real_sign_of_reference Ru Rt x k X K b κ Q Kn kn m₁ m₂ ε Bt T D E φ hQ hm₁ hm₂ hT hD hE hk hxc px
    lx p1 l1 lb hK hκ window agree sep (positive_congr hη.eqSymm (positive_natural E))
    (lower_congr hη.eqSymm (.eqRefl _) (.eqRefl _) (natural_point_lower E)) twisted budget

#print axioms real_sign_of_reference
#print axioms real_sign_of_reference_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReferenceModelSign
