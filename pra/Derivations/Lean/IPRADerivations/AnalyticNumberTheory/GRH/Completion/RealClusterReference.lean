import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelSign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterRightmost

/-!
# The real sign test for clustered roots, for the reference model

`ReferenceModelSign.real_sign_of_reference` instantiates `RealSignTest.real_sign_contradiction` by
the model of the reference formula (`ReferenceModelAlgebra.referenceModel`)

    `Ψ(x) = K/(x − b) − (G(x)/x − κ)/(x − 1)`,  `G(x) = ((Σ_t − Σ_u)(x) − 1)/Q`,

at a real point `1/2 ≤ x`, `1 − x ≥ 1/m₂`, `|x − b| ≥ 1/m₁`: the model is `C(x) − c(x)·(Σ_u − Σ_t)`
with `c(x) = 1/(Q·x(1 − x))` nonnegative real, `1/Q ≤ c(x) ≤ 2·m₂/Q`, and `|C(x)| ≤ B₀/Q`,
`B₀ = (Kn·m₁ + kn·m₂)·Q + 2·m₂`. This module does the same for the cluster test of
`RealClusterTest`: the hypotheses on the untwisted roots are those of
`RealClusterDominance.cluster_real_dominant` (a root `Ru_k` with `re (x − Ru_k) > 0` in the 45°
cone, `2·G·re (x − Ru_k) ≤ 1`, and the separation `|x − Ru_i| ≥ D/E` only for the roots to the
right of `x`), and the window value is only asked to have nonnegative real part.

* `real_sign_cluster_of_reference`: budget
  `(ε·Q + B₀·T + 2·m₂·Bt)·D + rightCount·E·T < G·T·D`; divided by `Q·T·D` it reads
  `(1/Q)·(G − rightCount·E/D) > ε/T + B₀/Q + (2·m₂/Q)·Bt/T`.
* `real_sign_rightmost_of_reference`: the same at a point to the right of the rightmost
  untwisted root (`RealClusterRightmost.rightmost`), without separation: budget
  `ε·Q + B₀·T + 2·m₂·Bt < G·T`.

Not proved here: the sign of the window, its agreement with the reference model at the real point,
the bound of the twisted sum, the conditions on `x − Ru_k`, the separation of the roots to the
right, and the hypotheses on `x`, `b`, `K`, `κ` (as in `ReferenceModelSign`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterReference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianPositiveRealArithmetic (sign positive)
open ReferenceModelAlgebra (referenceModel factor regular reference_model_split_of_lower lower_reflect)
open ReferenceModelReal (factor_positive factor_upper factor_lower regular_bounded)
open RealClusterCone (realPositive inCone realWithin)
open RealClusterDominance (rightCount rightSeparated)
open RealClusterTest (real_sign_cluster_roots)
open RealClusterRightmost (rightmost real_sign_rightmost)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The real sign test for clustered roots, for the reference model.** A window value with
nonnegative real part cannot agree, at a real point `1/2 ≤ x < 1` just to the right of a cluster
of untwisted roots around `Ru_k`, with the model of the reference formula. -/
theorem real_sign_cluster_of_reference (Ru Rt x k X K b κ Q Kn kn m₁ m₂ ε Bt T G D E : PTm n)
    (φ : Fm PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (hxc : Γ ⊢[PRAAx] canonical x) (px : Γ ⊢[PRAAx] positive x)
    (lx : Γ ⊢[PRAAx] lower x one two) (p1 : Γ ⊢[PRAAx] positive (qsub qone x))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂)
    (lb : Γ ⊢[PRAAx] lower (qsub x b) one m₁)
    (hK : Γ ⊢[PRAAx] bounded K Kn one) (hκ : Γ ⊢[PRAAx] bounded κ kn one)
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X (referenceModel K b κ (naturalPoint Q) Ru Rt x) ε T)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub x (entry Ru k)))
    (cone : Γ ⊢[PRAAx] inCone (qsub x (entry Ru k)))
    (close : Γ ⊢[PRAAx] realWithin (qsub x (entry Ru k)) G)
    (sep : Γ ⊢[PRAAx] rightSeparated Ru (length Ru) x k D E)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt
      ((ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T+two*m₂*Bt)*D+rightCount Ru (length Ru) x*E*T)
      (G*(T*D))) :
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
      (((ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T)*Q+two*m₂*(Bt*Q))*D+
        one*(rightCount Ru (length Ru) x*E)*(T*Q))
      (one*G*((T*Q)*D)) :=
    lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_right hQ budget)
  exact real_sign_cluster_roots Ru Rt x k X (regular K b κ (naturalPoint Q) x)
    (factor (naturalPoint Q) x) (ε*Q) (((Kn*m₁+kn*m₂)*Q+two*m₂)*T) (Bt*Q) (T*Q) (two*m₂) one Q G D E
    φ hTQ hQ hD hE hk window agree' regular'
    (factor_positive Q x m₂ hQ hm₂ hxc px lx p1 l1) (factor_upper Q x m₂ hQ hm₂ lx l1)
    (factor_lower Q x m₂ hQ hm₂ hxc px lx p1 l1) hpos cone close sep twisted' budget'

/-- **The real sign test for the reference model at a point to the right of the rightmost
untwisted root.** `Ru` has `N + 1` entries and `k = rightmost Ru N`; no untwisted root is
separated from `x`. -/
theorem real_sign_rightmost_of_reference (Ru Rt x N X K b κ Q Kn kn m₁ m₂ ε Bt T G : PTm n)
    (φ : Fm PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (hT : Γ ⊢[PRAAx] le one T) (hN : Γ ⊢[PRAAx] length Ru ≐ succ N)
    (hxc : Γ ⊢[PRAAx] canonical x) (px : Γ ⊢[PRAAx] positive x)
    (lx : Γ ⊢[PRAAx] lower x one two) (p1 : Γ ⊢[PRAAx] positive (qsub qone x))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone x) one m₂)
    (lb : Γ ⊢[PRAAx] lower (qsub x b) one m₁)
    (hK : Γ ⊢[PRAAx] bounded K Kn one) (hκ : Γ ⊢[PRAAx] bounded κ kn one)
    (window : Γ ⊢[PRAAx] sign (fstT X))
    (agree : Γ ⊢[PRAAx] distanceBounded X (referenceModel K b κ (naturalPoint Q) Ru Rt x) ε T)
    (hpos : Γ ⊢[PRAAx] realPositive (qsub x (entry Ru (rightmost Ru N))))
    (cone : Γ ⊢[PRAAx] inCone (qsub x (entry Ru (rightmost Ru N))))
    (close : Γ ⊢[PRAAx] realWithin (qsub x (entry Ru (rightmost Ru N))) G)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) x) Bt T)
    (budget : Γ ⊢[PRAAx] lt (ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T+two*m₂*Bt) (G*T)) :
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
      ((ε*Q+((Kn*m₁+kn*m₂)*Q+two*m₂)*T)*Q+two*m₂*(Bt*Q)) (one*G*(T*Q)) :=
    lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_right hQ budget)
  exact real_sign_rightmost Ru Rt x N X (regular K b κ (naturalPoint Q) x)
    (factor (naturalPoint Q) x) (ε*Q) (((Kn*m₁+kn*m₂)*Q+two*m₂)*T) (Bt*Q) (T*Q) (two*m₂) one Q G φ
    hTQ hQ hN window agree' regular'
    (factor_positive Q x m₂ hQ hm₂ hxc px lx p1 l1) (factor_upper Q x m₂ hQ hm₂ lx l1)
    (factor_lower Q x m₂ hQ hm₂ hxc px lx p1 l1) hpos cone close twisted' budget'

#print axioms real_sign_cluster_of_reference
#print axioms real_sign_rightmost_of_reference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterReference
