import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialTails

/-! The extra grid exponent pays all observations for the initial
prime transform. Compute this reserve after the cutoff, using only
the cutoff and requested precision, never the grid exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialFunding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourInitialDeterminant (clocks)
open RHContourInitialModel (minimum clock precision)
open RHContourInitialObservation (bits)
open RHContourInitialTails (accuracy denominator threshold)
open RHContourInitialTransfer (extra source)
open RHContourMellinTablePayment (comparisonBits)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (nameClock)
open StageOneOverlapLogDerivative (progressionPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reserve (q k L m A : PTm n) := extra k L (succ m)+bits L (succ m)+
  minimum (denominator k L m A) k L (unit L)+succ (comparisonBits q m)

ipra_subst reserve

private theorem later (q d b k L m v : PTm n)
    (hv : Γ ⊢[PRAAx] le (succ (comparisonBits q m)) v) :
    Γ ⊢[PRAAx] le (progressionPrecision (succ (comparisonBits q m)) b)
      (nameClock (precision q d b k L (succ m) v) b) := by
  refine le_trans ?_ (RetainedEulerQuotientSchedule.observation_later _ _ _)
  have hr : Γ ⊢[PRAAx] le v (precision q d b k L (succ m) v) := by
    unfold precision WideRightSchedule.widePrecisionLevel DecayScheduleSmall.decayPrecisionLevel
    exact le_trans (le_add_left _ _) (le_trans (le_add_left _ _)
      (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))))
  exact add_le_add_right _ (add_le_add_right _ (le_trans hv hr))

theorem paid (g : Grid) (P : PTm 1) (q d k x L m A : PTm n)
    (lower : Γ ⊢[PRAAx] le (succ k) L) (upper : Γ ⊢[PRAAx] le L (k+succ k))
    (large : Γ ⊢[PRAAx] le (threshold q (accuracy m A)) k)
    (cut : Γ ⊢[PRAAx] scalarAt g.source.cutoff x ≐ unit L)
    (enough : Γ ⊢[PRAAx] le (reserve q k L m A) (scalarAt g.gridClock x))
    (logs : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt g.logClock x))
    (observe : Γ ⊢[PRAAx] scalarAt P x ≐ clock q d (denominator k L m A) k L (succ m)
      (scalarAt g.gridClock x)) :
    Γ ⊢[PRAAx] clocks g P q d k x L m (denominator k L m A) := by
  have hv := le_trans (le_add_right _ _) enough
  have hm := le_trans (le_add_left _ _) hv
  have he := le_trans (le_add_left _ _) (le_trans (le_add_right _ _) hv)
  refine .andI (RHContourInitialTails.pay q k L m A lower upper large)
    (.andI ?_ (.andI observe (.andI (le_trans he logs)
      (later _ _ _ _ _ _ _ (le_trans (le_add_left _ _) enough)))))
  ipra_rw [cut]
  exact hm

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialFunding
