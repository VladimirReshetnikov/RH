import IPRADerivations.Algebra.DividedPowers.CurveSeriesMap
import IPRADerivations.Algebra.FiniteSeries.IntegralTwistMap
import IPRADerivations.Algebra.FiniteSeries.PrimeCharacter

/-! # An integral twist of the curve series under a coefficient homomorphism

The curve series is natural under coefficient homomorphisms of the same
modulus (`jet_map_curve_series`), and so is an integral twist
(`integral_twist_map`). Together: an integral twist of the curve series at a
parameter `X` gives an integral twist of the curve series of the image
constants at any element equal to the image of `X` (`curve_twist_map`).

In the ramified test the point of the twist is a scalar, which the
homomorphism fixes (`ramified_twist_map`). -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The curve series at an element equal to the image of the parameter. -/
theorem jet_map_curve_series_at (φ : PTm 2) (p k D R S J r s x X X' d a h : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (hX : Γ ⊢[PRAAx] inst2 φ X x ≐ X') :
    Γ ⊢[PRAAx] jetMap φ (succ d) x (curveSeries p k D R S X d a h) ≐
      curveSeries p k J r s X' d (inst2 φ a x) (inst2 φ h x) := by
  refine (jet_map_curve_series φ p k D R S J r s x X d a h hq hD hR hJ hr hom).eqTrans ?_
  ipra_rw [hX] using [subst_curveSeries]

variable [UnitalCoefficients] [CoordinateCoefficients]

/-- An integral twist of the curve series passes to the curve series of the image constants. -/
theorem curve_twist_map (φ : PTm 2) (p k D R S J r s x X X' d e z g a h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (hX : Γ ⊢[PRAAx] inst2 φ X x ≐ X')
    (test : Γ ⊢[PRAAx] integralTwist p k D R S d e z g (curveSeries p k D R S X d a h)) :
    Γ ⊢[PRAAx] integralTwist p k J r s d e (inst2 φ z x) g
      (curveSeries p k J r s X' d (inst2 φ a x) (inst2 φ h x)) :=
  integral_twist_congr p k J r s d e g (.eqRefl _)
    (jet_map_curve_series_at φ p k D R S J r s x X X' d a h hq hD hR hJ hr hom hX)
    (integral_twist_map φ p k D R S J r s x d e z g _ hp hk hq hD hR hJ hr hom test)

/-- The ramified test on the curve series passes to the curve series of the image constants. -/
theorem ramified_twist_map (φ : PTm 2) (p k D R S J r s x X X' d a h c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (hX : Γ ⊢[PRAAx] inst2 φ X x ≐ X')
    (test : Γ ⊢[PRAAx] integralTwist p k D R S d one (primeLift p k D R S c) (inverseWeight p c)
      (curveSeries p k D R S X d a h)) :
    Γ ⊢[PRAAx] integralTwist p k J r s d one (primeLift p k J r s c) (inverseWeight p c)
      (curveSeries p k J r s X' d (inst2 φ a x) (inst2 φ h x)) := by
  unfold primeLift at test ⊢
  exact integral_twist_congr p k J r s d one _
    (coeff_map_scalar φ (pw p k) D R S (pw p k) J r s x _ hq hD hR hq hJ hr hom) (.eqRefl _)
    (curve_twist_map φ p k D R S J r s x X X' d one _ _ a h hp hk hq hD hR hJ hr hom hX test)

#print axioms jet_map_curve_series_at
#print axioms curve_twist_map
#print axioms ramified_twist_map

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
