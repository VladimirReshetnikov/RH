import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrecision

/-! At the common root clock for the grid of size p W,
the one-entry correction to the additive cycle is at most
1/W. No field assumption is needed for this estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open CharacterAdditiveCycleCancellation (additiveCycle body row_at)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalHorner (qzero canonical)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open SpreadNeighborTable (clock cycle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (p W : PTm n) := clock p (p*W)

private theorem change (x a W : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (ha : Γ ⊢[PRAAx] canonical a) (h : Γ ⊢[PRAAx] bounded a one W) :
    Γ ⊢[PRAAx] distanceBounded (qsub x a) x one W := by
  apply distance_symmetric _ _ _ _ hw
  refine bound_congr ?_ (.eqRefl _) (.eqRefl _) h
  ipra_gauss_eq with [ha]

theorem correction (p W : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] bounded (additiveCycle (precision p W) p one) one W := by
  have h := le_trans Common.one_le_two hp
  have w := Common.one_le_mul p W h hw
  exact bounded_radius_mono _ _ _ _ _ w hw (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))
    (cycle p (p*W) one h w (le_congr (.eqRefl _) (Euler.rem_small hp hp).eqSymm (le_refl _)))

theorem sample_error (p W i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hw : Γ ⊢[PRAAx] le one W) :
    let q := precision p W
    Γ ⊢[PRAAx] distanceBounded (sample q p i) (rootSample q p i) one W := by
  intro q
  let a := additiveCycle q p one
  have c := correction p W hp hw
  ipra_cases (eq_or_ne i one) as [hit,miss] with [hw,c]
  · exact distance_congr (qsub_congr (.eqRefl _) (spike_hit one a i hit).eqSymm)
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (change _ a W hw (sum_canonical _ _ _) c)
  · exact distance_congr (qsub_congr (.eqRefl _) (spike_miss one a i miss).eqSymm)
      (.eqRefl _) (.eqRefl _) (.eqRefl _) (change _ qzero W hw
        (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _))
        (bounded_radius_mono _ _ _ _ _ (le_refl one) hw (by ipra_le!) MetricTactics.bounded_qzero))

#print axioms correction
#print axioms sample_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
