import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermCauchy
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivativeDilation

/-!
# The coefficient bound and the logarithmic derivative of a dilated table

Let `P` be a coefficient table of length `d+1` with the disk cap

    |P(w)| ≤ M   for every `w` with `|w| ≤ R/S`                  (`diskCap P R S M 1`),

and let `Q = dilated P d (R/S)` be the dilated table, `Q(u) = P((R/S)·u)`. Proved:

* `coefficients_of_cap`: every coefficient of `Q` has norm at most `M`
  (`coefficientBounds Q M`), the hypothesis of `LargeValueSearch.large_log_deriv`. Proof: the
  points `(R/S)·w` with `|w| = 1` lie in the capped disk, so `Q` is bounded by `M` on the unit
  circle, and `PrimeRemainderCauchyScaledCircle.normalized_coefficient_bounds` is the finite Cauchy
  estimate on that circle.
* `value_dilation`: `Q(u) = P((R/S)·u)` (`GaussianRationalPolynomialDilation.dilation_evaluation`).
* `derivative_dilation`: `P'((R/S)·u) = (S/R)·Q'(u)` for canonical `u` (from
  `GaussianRationalHornerDerivativeDilation.derivative_unscaled`).
* `logDeriv_dilation`: hence `P'/P` at `(R/S)·u` is `(S/R)·(Q'/Q)(u)`: the logarithmic derivative
  transforms with the factor `S/R`.
* `large_after_dilation`: `|Q'/Q(u)| ≥ A/B` gives `|P'/P((R/S)·u)| ≥ (S·A)/(R·B)`.

So a search in the normalised coordinate `u` (where the contractive disk `|u| ≤ p/(p+1)` of
`LargeValueChain` lives) reads back as a statement about `P` at the point `(R/S)·u`.

Not proved here: nothing beyond the displayed hypotheses (length of the table, `R, S ≥ 1`, the disk
cap, canonicity of the normalised point).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValuePathCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_represents
  radius_numerator_norm subst_radiusPoint)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalHorner (canonical evaluate qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialDilation (dilated dilation_evaluation)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle unitCircle subst_unitCircle
  normalized_coefficient_bounds)
open LargeValueChain (logDeriv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The coefficient bound -/

/-- A point `(R/S)·w` of the circle of radius `R/S` lies in the capped disk. -/
theorem circle_point (P R S M w : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] diskCap P R S M one) (hw : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] bounded (evaluate P (qmul (radiusPoint R S) w)) M one :=
  disk_cap_at P R S M one _ cap
    (bound_congr (.eqRefl _) (Common.mul_one_right R) (Common.mul_one_right S)
      (bounded_product _ _ R S one one hS (le_refl one) (radius_bounded R S hS)
        (GaussianRationalPowerAlgebra.unit_bounded w hw)))

/-- The cap on the circle of radius `R/S`. -/
theorem cap_circle (P R S M : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] diskCap P R S M one) :
    Γ ⊢[PRAAx] evaluatedCircle P (radiusPoint R S) M one := by
  unfold evaluatedCircle
  ipra_enter [hw] with [hS, cap] using [subst_diskCap, subst_unitCircle, subst_radiusPoint]
  exact circle_point _ _ _ _ (var 0) hS cap hw

/-- **The coefficient bound from a disk cap.** If `|P| ≤ M` on `|w| ≤ R/S`, every coefficient of
the dilated table `Q(u) = P((R/S)·u)` has norm at most `M`. -/
theorem coefficients_of_cap (P d R S M : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hS : Γ ⊢[PRAAx] le one S) (cap : Γ ⊢[PRAAx] diskCap P R S M one) :
    Γ ⊢[PRAAx] coefficientBounds (dilated P d (radiusPoint R S)) M :=
  normalized_coefficient_bounds P d (radiusPoint R S) M hP (cap_circle P R S M hS cap)

/-! ## Values, derivatives and the logarithmic derivative -/

/-- `Q(u) = P((R/S)·u)`. -/
theorem value_dilation (P d R S u : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (dilated P d (radiusPoint R S)) u ≐ evaluate P (qmul (radiusPoint R S) u) :=
  dilation_evaluation P d (radiusPoint R S) u hP

/-- `P'((R/S)·u) = (S/R)·Q'(u)` for canonical `u`. -/
theorem derivative_dilation (P d R S u : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] le one R) (hS : Γ ⊢[PRAAx] le one S) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate P (qmul (radiusPoint R S) u) ≐
      qmul (radiusPoint S R)
        (GaussianRationalHornerDerivative.evaluate (dilated P d (radiusPoint R S)) u) := by
  have inv : Γ ⊢[PRAAx] qmul (radiusPoint S R) (radiusPoint R S) ≐ GaussianRationalReciprocal.qone :=
    GaussianRationalTravelScaling.inverse_radius R S hR hS
  have back : Γ ⊢[PRAAx] qmul (radiusPoint S R) (qmul (radiusPoint R S) u) ≐ u :=
    GaussianRationalInvertibleNorm.qmul_roundtrip _ _ u inv hu
  have der : Γ ⊢[PRAAx] qmul (radiusPoint S R)
      (GaussianRationalHornerDerivative.evaluate (dilated P d (radiusPoint R S))
        (qmul (radiusPoint S R) (qmul (radiusPoint R S) u))) ≐
      GaussianRationalHornerDerivative.evaluate P (qmul (radiusPoint R S) u) :=
    GaussianRationalHornerDerivativeDilation.derivative_unscaled P d R S _ hP hR hS
  have at_u : Γ ⊢[PRAAx]
      GaussianRationalHornerDerivative.evaluate (dilated P d (radiusPoint R S))
        (qmul (radiusPoint S R) (qmul (radiusPoint R S) u)) ≐
      GaussianRationalHornerDerivative.evaluate (dilated P d (radiusPoint R S)) u := by
    ipra_congr (GaussianRationalHornerDerivative.evaluate (var 0) (var 1) : PTm 2)
      with [Prf.eqRefl (dilated P d (radiusPoint R S)), back]
  exact der.eqSymm.eqTrans (qmul_congr (.eqRefl _) at_u)

/-- **The logarithmic derivative under the dilation.** For canonical `u`,
`P'/P((R/S)·u) = (S/R)·(Q'/Q)(u)`. -/
theorem logDeriv_dilation (P d R S u : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] le one R) (hS : Γ ⊢[PRAAx] le one S) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] logDeriv P (qmul (radiusPoint R S) u) ≐
      qmul (radiusPoint S R) (logDeriv (dilated P d (radiusPoint R S)) u) := by
  have hD := derivative_dilation P d R S u hP hR hS hu
  have hV := (value_dilation P d R S u hP).eqSymm
  have step : Γ ⊢[PRAAx]
      quotient (GaussianRationalHornerDerivative.evaluate P (qmul (radiusPoint R S) u))
        (evaluate P (qmul (radiusPoint R S) u)) ≐
      quotient (qmul (radiusPoint S R)
          (GaussianRationalHornerDerivative.evaluate (dilated P d (radiusPoint R S)) u))
        (evaluate (dilated P d (radiusPoint R S)) u) := by
    ipra_congr (quotient (var 0) (var 1) : PTm 2) with [hD, hV]
  exact step.eqTrans (GaussianReciprocalHorner.qmul_associative _ _ _)

/-- `|S/R| ≥ S/R`. -/
theorem radius_lower (S R : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] lower (radiusPoint S R) S R :=
  lower_from_representation (radiusPoint S R) (radiusNumerator S) R S R hR hR
    (radius_represents S R hR)
    (le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] S*S*(R*R) ≐ R*R*(S*S)).eqTrans
        (congrMul (.eqRefl _) (radius_numerator_norm S).eqSymm))
      (le_refl _))

/-- **A large logarithmic derivative read back through the dilation.** For canonical `u`,
`|Q'/Q(u)| ≥ A/B` gives `|P'/P((R/S)·u)| ≥ (S·A)/(R·B)`. -/
theorem large_after_dilation (P d R S u A B : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hR : Γ ⊢[PRAAx] le one R) (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (hu : Γ ⊢[PRAAx] canonical u)
    (big : Γ ⊢[PRAAx] lower (logDeriv (dilated P d (radiusPoint R S)) u) A B) :
    Γ ⊢[PRAAx] lower (logDeriv P (qmul (radiusPoint R S) u)) (S*A) (R*B) :=
  lower_congr (logDeriv_dilation P d R S u hP hR hS hu).eqSymm (.eqRefl _) (.eqRefl _)
    (product_lower _ _ S R A B hR hB (radius_lower S R hR) big)

#print axioms coefficients_of_cap
#print axioms logDeriv_dilation
#print axioms large_after_dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValuePathCap
