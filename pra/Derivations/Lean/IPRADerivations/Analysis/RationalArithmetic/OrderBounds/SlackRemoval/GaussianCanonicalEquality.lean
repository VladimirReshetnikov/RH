import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.GaussianRationalSlackRemoval
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! # Equality of canonical Gaussian rationals at a computed dyadic precision -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalSlackRemoval (slack slack_removal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem remove {x y c : PTm n} (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y)
    (near : Γ ⊢[PRAAx] distanceBounded x y c
      (unit (GaussianRationalSlackRemoval.precision (qsub x y) zero one c))) :
    Γ ⊢[PRAAx] x ≐ y := by
  let D := qsub x y
  let t := GaussianRationalSlackRemoval.precision D zero one c
  have guard : Γ ⊢[PRAAx] slack D zero one c t :=
    bound_congr (.eqRefl _) (by ipra_ring)
      (show Γ ⊢[PRAAx] pw two t ≐ one*pw two t from (one_mul _).eqSymm) near
  have vanish := slack_removal_at D zero one c (le_refl _) guard
  have norm := GaussianRationalMetric.bounded_zero_norm D (GaussianRationalL1.rawGaussian D)
    (GaussianRationalL1.rawDen D) one (GaussianRationalL1.raw_den_positive D) (le_refl _)
    (GaussianRationalL1.raw_represents D) vanish
  have diff := GaussianRationalFiniteRoots.canonical_zero_of_norm_zero D (qsub_canonical x y) norm
  have same := (GaussianRationalValueEquality.recode_eq_iff_difference_zero x y).iffMpr diff
  exact (recode_eq x hx).eqSymm.eqTrans (same.eqTrans (recode_eq y hy))

#print axioms remove

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
