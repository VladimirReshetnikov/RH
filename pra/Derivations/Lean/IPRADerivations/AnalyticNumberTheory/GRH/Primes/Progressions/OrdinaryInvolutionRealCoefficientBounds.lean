import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailMargin

/-! The request's centre and barrier coefficients have a common bound
independent of the real determinant mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalMetric (bounded)
open KappaLinkBound (kappaCap)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourAnchorPayment (padding)
open RHContourRealAnchor (minimum)
open RHContourRealModelReference (anchor)
open RHContourTailMargin (tailCoefficient)
open WeightedContourRH (chartOrigin)

variable {Γ : List (Fm PTm 1)} (r : Request)

def priorRadius := one+num 4+kappaCap modulus r.d r.w.J

theorem coefficient_bounds (t m : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N) (hK : r.K = tailCoefficient)
    (hpad : Γ ⊢[PRAAx] le (padding modulus r.d r.w.J) t) :
    Γ ⊢[PRAAx] bounded r.K r.priorRadius one ⋏
      bounded (anchor r.w.f (chartOrigin r.w.J) (r.realRegular t m) (r.realTwisted t m))
        r.priorRadius one := by
  have starts : Γ ⊢[PRAAx] le (minimum modulus r.d r.w.J) (padding modulus r.d r.w.J) := by
    unfold padding
    exact le_trans (le_add_right _ _) (le_trans (le_add_right _ _)
      (le_trans (le_add_right _ _) (le_add_right _ _)))
  have late : Γ ⊢[PRAAx] le (minimum modulus r.d r.w.J) (r.realStage t m) :=
    le_trans starts (le_trans hpad (le_add_right _ _))
  have kap := RHContourRealAnchor.bound modulus r.d r.w.J (r.realStage t m) (r.selected hN) late
  have K₀ : Γ ⊢[PRAAx] bounded r.K (num 4) one := by rw [hK]; exact radius_bounded _ _ (le_refl _)
  exact .andI (bounded_radius_mono_one
    (le_trans (le_add_left _ _) (le_add_right _ _)) K₀)
    (bounded_radius_mono_one (le_add_left _ _) kap)

#print axioms coefficient_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
