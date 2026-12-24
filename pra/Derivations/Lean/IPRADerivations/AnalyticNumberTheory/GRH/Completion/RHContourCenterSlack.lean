import IPRADerivations.Analysis.FiniteOperations.PeriodicGrids.Observations.GaussianSignedObservationComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailCentre

/-! One-sided comparison of two independently rounded centres. The
upward shift covers the early anchor error, so the cutoff accuracy
only has to pay for the fresh observation and the two roundings. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCenterSlack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_weaken)
open GaussianGammaRealValues (projection)
open GaussianRationalHorner (qadd_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianSignedObservationGrid (rounded)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderTwistOrdinal (table)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (axis canonical_axis_roundtrip)
open RHContourAnchorPayment (padding)
open RHContourInitialStages (stage)
open RHContourRealAnchor (value)

export GaussianSignedObservationComparison (signed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem upward (a z m : PTm n)
    (near : Γ ⊢[PRAAx] distanceBounded a z one (unit (m+num 5))) :
    Γ ⊢[PRAAx] rationalLE (fstT (projection z)) (fstT (RHContourUpperAnchor.upper a m)) :=
  GaussianSignedObservationComparison.upward a z one (unit (succ m)) (unit_positive _)
    (dyadic_weaken _ _ _ _ _ (by ipra_le!) near)

theorem center_slack (q d J t m r s k F G : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (ht : Γ ⊢[PRAAx] le (padding q d J) t)
    (hs : Γ ⊢[PRAAx] le (centerClock (r+two) q J) s)
    (hf : Γ ⊢[PRAAx] le (unit (r+two)) F) (hg : Γ ⊢[PRAAx] le (unit (r+two)) G)
    (cut : Γ ⊢[PRAAx] le (num 3*k) (unit r)) :
    let a := value q d J (stage q d J t m)
    let x := rounded (center s q d J (table q d)) F
    let w := rounded (RHContourUpperAnchor.upper a m) G
    Γ ⊢[PRAAx] le (num 3*k*(F*w.neg+G*x.pos)) (num 3*k*(G*x.neg+F*w.pos)+F*G) := by
  intro a x w
  let b := RHContourUpperAnchor.upper a m
  have real : Γ ⊢[PRAAx] axis b := (RHContourUpperAnchor.paid q d J t m src ht).andE₁
  have eq : Γ ⊢[PRAAx] projection b ≐ b :=
    canonical_axis_roundtrip b (qadd_canonical _ _) real
  have cost : Γ ⊢[PRAAx] le (num 3*(num 3*k)) (unit (r+two)) := by
    have e : Γ ⊢[PRAAx] unit (r+two) ≐ unit r*num 4 :=
      (pw_add two r two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))
    ipra_le! with [cut,e]
  have h := RHContourAnchorCenter.compare q d J t m (r+two) s src ht hs
  exact signed b _ _ _ _ _ _ (unit_positive _) hf hg cost h.andE₂
    (rationalLE_congr (.eqRefl _) (congrFst eq.eqSymm) (upward a _ m h.andE₁))

#print axioms upward
#print axioms center_slack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCenterSlack
