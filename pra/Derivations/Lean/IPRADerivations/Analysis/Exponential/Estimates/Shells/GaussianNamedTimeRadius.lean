import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianNamedTimeLower
import IPRADerivations.Analysis.Names.Approximation.GaussianNameBounds
import IPRADerivations.Analysis.Names.Order.GaussianNaturalSampleLower

/-! # Computing a time radius from the zeroth observation

A unit of slack in the real lower bound covers the error at every
precision. At zero the sign of the observations suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedTime

open_ipra

open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianConstantName (constantF)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedPositiveExponentialOrder (positiveSamples positive_at realOrder)
open GaussianRationalNaturalScale (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem input_of_order (f : PR 2) (x J : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x)
    (hpos : Γ ⊢[PRAAx] positiveSamples f x)
    (hJ : Γ ⊢[PRAAx] (J ≐ zero ⋎ realOrder constantF f (naturalPoint (succ J)) x)) :
    Γ ⊢[PRAAx] input f (J+GaussianNameBounds.U f x) x J := by
  refine .andI (.andI hf ?_) (.andI (le_add_right _ _) ?_)
  · ipra_enter with [hf] using [GaussianEuclideanDistanceName.subst_pointCN,
      GaussianNameBounds.subst_U]
    exact bounded_radius_mono_one (le_trans (le_add_left _ _) (le_add_right _ _))
      (GaussianNameBounds.sample_bound f _ (var 0) hf)
  · ipra_enter with [hpos,hJ] using [GaussianNamedPositiveExponentialOrder.subst_positiveSamples,
      GaussianNamedPositiveExponentialOrder.subst_realOrder,GaussianRationalNaturalScale.subst_naturalPoint]
    exact .andI (positive_at f _ (var 0) hpos)
      (GaussianNaturalSampleLower.sample_lower f _ _ (var 0) hpos hJ)

#print axioms input_of_order

end LeanProofs.IPRA.Analysis.GaussianNamedTime
