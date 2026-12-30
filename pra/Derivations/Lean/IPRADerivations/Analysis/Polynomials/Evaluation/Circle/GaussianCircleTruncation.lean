import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCauchyScaledCircle
import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerRatioTail
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialLowPrefix
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Truncation on a smaller circle

Rescale a point by a rational radius without imposing a canonical
representation. A cap on the larger circle controls every scaled
coefficient, so the geometric tail is independent of the original
degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCircleTruncation

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyScaledCircle
  (evaluatedCircle normalized_coefficient_bounds)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem radius_rescale (a b z : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] recode (qmul (radiusPoint a b) (qmul (radiusPoint b a) z)) ≐ recode z := by
  unfold recode
  ipra_gauss_eq using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

theorem point_rescale (r z : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] recode (qmul (radiusPoint r one) (qmul (radiusPoint one r) z)) ≐ recode z :=
  radius_rescale r one z hr (le_refl one)

/-- `(1/r)·ζ` for `|ζ| ≤ ρ/S`, `J·ρ ≤ r·S`: at most `1/J`. -/
theorem rescaled_bound (r J ρ S ζ : PTm n) (hr : Γ ⊢[PRAAx] le one r) (hJ : Γ ⊢[PRAAx] le one J)
    (hS : Γ ⊢[PRAAx] le one S) (hρ : Γ ⊢[PRAAx] le (J*ρ) (r*S))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one r) ζ) one J :=
  bounded_radius_mono _ (one*ρ) (r*S) one J (by ipra_metric_pos) hJ
    (le_congr (by ipra_ring) (by ipra_ring) hρ)
    (bounded_product _ ζ one r ρ S hr hS (radius_bounded one r hr) hζ)

/-- `|P(t·w) − T_d P(t·w)| ≤ 2·A/J^(d+1)` for `|w| ≤ 1/J`, `J ≥ 2`, from `|P(t·z)| ≤ A` on
`|z| = 1`. The constants are independent of the degree `D` of the table. -/
theorem circle_ratio_tail (P D d t A J w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one)
    (hJ : Γ ⊢[PRAAx] le two J) (hw : Γ ⊢[PRAAx] bounded w one J) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul t w)) (evaluate (GaussianPolynomialLowPrefix.polynomial P D d) (qmul t w))
      (A*succ one*pw one (succ d)) (pw J (succ d)) :=
  distance_congr (.eqRefl _)
    (GaussianPolynomialLowPrefix.original_evaluation P D d (qmul t w) hd).eqSymm (.eqRefl _)
    (.eqRefl _)
    (GaussianContractiveHornerRatioTail.finite_tail_ratio P D d t w A J hP hd
      (normalized_coefficient_bounds P D t A hP circle) hJ hw)

#print axioms radius_rescale
#print axioms point_rescale
#print axioms rescaled_bound
#print axioms circle_ratio_tail

end LeanProofs.IPRA.Analysis.GaussianCircleTruncation
