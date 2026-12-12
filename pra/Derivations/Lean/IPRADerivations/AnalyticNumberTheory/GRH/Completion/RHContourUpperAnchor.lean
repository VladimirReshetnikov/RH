import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorPayment

/-! A small upward shift leaves a one-sided reserve at the centre
while preserving the original accuracy and the same split stage. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourUpperAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianExponentialReference (dyadic_rescale dyadic_weaken)
open GaussianGammaRealValues (projection)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open KappaLinkBound (kappaCap)
open PrimeRemainderCenterName (source)
open RationalGaussianEmbedding (axis axis_add)
open RHContourAnchorPayment (padding)
open RHContourInitialStages (stage)
open RHContourRealAnchor (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def upper (a m : PTm n) := qadd (projection a) (radiusPoint one (unit (succ m)))

ipra_subst upper

theorem projection_error (q d J t m : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (ht : Γ ⊢[PRAAx] le (padding q d J) t) :
    let a := value q d J (stage q d J t m)
    Γ ⊢[PRAAx] distanceBounded (projection a) a one (unit (m+num 3)) := by
  intro a
  apply RHContourAnchorPayment.projection_error _ _ _ _ _ src
  have e := RHContourQueryStages.linear (Γ := Γ) q d J zero m
  ipra_rw [zero_add] at e
  unfold stage
  ipra_rw [e]
  ipra_le! with [ht] using [RHContourQueryStages.budget]

theorem displacement (a m : PTm n) :
    Γ ⊢[PRAAx] qsub (upper a m) (projection a) ≐ radiusPoint one (unit (succ m)) := by
  ipra_gauss_eq using [upper]

theorem paid (q d J t m : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (ht : Γ ⊢[PRAAx] le (padding q d J) t) :
    let a := value q d J (stage q d J t m)
    Γ ⊢[PRAAx] axis (upper a m) ⋏ bounded (upper a m) (kappaCap q d J+one) one ⋏
      distanceBounded (upper a m) a one (unit m) := by
  intro a
  have real := RHContourRealAnchor.real q d J (stage q d J t m) src
    (le_trans (by ipra_le! using [padding]) (le_trans ht (le_add_right _ _)))
  have pos := unit_positive (Γ := Γ) (succ m)
  have jump : Γ ⊢[PRAAx] distanceBounded (upper a m) (projection a) one (unit (succ m)) :=
    bound_congr (displacement a m).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded _ _ pos)
  have norm := norm_from_distance_same (le_refl _)
    (distance_radius_mono_den (le_refl _) pos jump) real.andE₂
  have both := distance_triangle_same _ _ _ _ _ _ pos jump
    (dyadic_weaken _ _ _ _ _ (by ipra_le!) (projection_error q d J t m src ht))
  have twoUnits : Γ ⊢[PRAAx] le (one+one) (unit one) :=
    le_trans (by ipra_le!) (RationalClosure.succ_le_two_pow one)
  exact .andI (axis_add _ _ real.andE₁ (actual_positive_fraction _ _ pos).andE₁)
    (.andI (bound_congr (.eqRefl _) (add_comm _ _) (.eqRefl _) norm)
      (dyadic_rescale twoUnits (by ipra_le!) both))

#print axioms projection_error
#print axioms displacement
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourUpperAnchor
