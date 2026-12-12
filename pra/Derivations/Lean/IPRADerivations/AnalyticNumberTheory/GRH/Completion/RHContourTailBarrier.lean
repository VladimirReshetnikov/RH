import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrierAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourBarrierRebase

/-! At a node a/b ≤ T the rational upper barrier is at least 2/T.
Compare it with the doubled exponential at the prescribed clock.
An auxiliary, node-dependent clock stays inside the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailBarrier

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared (pw_le_cancel)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_two_errors)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds)
open PrimeRemainderPositiveLaplaceBarrierAgreement
  (barrierClock exponentialClock observations_agree doubledExponential)
open PrimeRemainderPositiveLaplaceBarrierName (sample)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (nameF data name_regular)
open RationalValueBounds (positive_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower (a b j k D T : PTm n) (hab : Γ ⊢[PRAAx] le b a)
    (hb : Γ ⊢[PRAAx] le one b) (hT : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] le a (b*T)) (hj : Γ ⊢[PRAAx] le j (succ k)) :
    Γ ⊢[PRAAx] le (two*D) (T*barrier a b j (succ k) D) := by
  let w := succ k
  let B := barrier a b j w D
  have ha : Γ ⊢[PRAAx] le (pw a j) (pw b j*pw T w) := by
    refine le_trans (le_congr (.eqRefl _) (pw_mul_bases b T j) (pw_le_pw j h)) ?_
    apply mul_le_mul_left
    ipra_pow_le with [hT,hj]
  have cleared := le_trans (barrier_bounds a b j w D hab).andE₂.andE₁ (mul_le_mul_right (pw B w) ha)
  have e : Γ ⊢[PRAAx] pw b j*pw T w*pw B w ≐ pw b j*pw (T*B) w :=
    (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_mul_bases _ _ _).eqSymm)
  exact pw_le_cancel (positive_cancel (pw_one_le hb j)
    (le_congr (.eqRefl _) e cleared))

theorem close (a b j k u p r : PTm n) (hab : Γ ⊢[PRAAx] le b a)
    (hb : Γ ⊢[PRAAx] le one b) (hu : Γ ⊢[PRAAx] le (barrierClock k r) u)
    (hp : Γ ⊢[PRAAx] le r p) :
    Γ ⊢[PRAAx] distanceBounded (sample u a b j (succ k)) (doubledExponential a b j (succ k) p)
      (num 5) (unit r) := by
  let w := succ k
  let q := r + exponentialClock a b j k r
  have hr := unit_positive (Γ := Γ) r
  have left := observations_agree a b j k r u q hab hb hu (le_add_left _ _)
  have right : Γ ⊢[PRAAx] distanceBounded (doubledExponential a b j w q) (doubledExponential a b j w p)
      (two*two) (unit r) :=
    distance_mul_left_one hr (radius_bounded two one (le_refl _))
      (distance_two_errors _ _ _ _ _ (unit_positive q) (unit_positive p) hr
        (unit_monotone (le_add_right _ _)) (unit_monotone hp)
        (GaussianNameEquivalence.point_at nameF (data a b j w) q p (name_regular _ _ _ _ (le_trans hb hab) hb)))
  ipra_metric_chain [left,right] with [hr]

#print axioms lower
#print axioms close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailBarrier
