import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenterComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothProjection
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus

/-! Round the centre on the actual factorial lattice of the arithmetic
source. Both signed coordinates use the same denominator as the
integer near-power inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianSignedObservationGrid (rounded)
open GaussianSignedObservationReadback (rounded_distance)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderZerothCenterComparison (signed_readback)
open PrimeRemainderZerothProjection (projection_readback)
open RHContourTailGrid (observe x at_base)
open RHContourTailNode (centre stored)
open RHContourTailParameters (precision)
open RationalGaussianEmbedding (axis axis_roundtrip)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem error (κ F : PTm n) (hκ : Γ ⊢[PRAAx] axis κ) (hF : Γ ⊢[PRAAx] le one F) :
    let a := rounded κ F
    Γ ⊢[PRAAx] distanceBounded κ (centre a.pos a.neg F) one F := by
  intro a
  have h := distance_congr ((axis_roundtrip κ hκ).eqTrans (projection_readback κ)).eqSymm
    (signed_readback a.pos a.neg F hF).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hF (rounded_distance κ F hF))
  exact bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) h

variable (g : Grid) (κ : PTm 1)

def height := scalarAt g.source.horizon x
def pair := rounded κ (fact (height g))

def observation (T L : PTm 1) := observe g T L (pair g κ).pos (pair g κ).neg

theorem close {Δ : List (Fm PTm 1)} (T L : PTm 1)
    (hκ : Δ ⊢[PRAAx] axis κ) (hh : Δ ⊢[PRAAx] le (unit (precision L)) (height g)) :
    Δ ⊢[PRAAx] distanceBounded κ (stored (observation g κ T L) x) one (unit (precision L)) := by
  let a := pair g κ
  have hc : Δ ⊢[PRAAx] stored (observation g κ T L) x ≐ centre a.pos a.neg (fact (height g)) := by
    change Δ ⊢[PRAAx] centre (scalarAt (RHContourQuery.lift a.pos) x)
      (scalarAt (RHContourQuery.lift a.neg) x) (fact (height g)) ≐ _
    ipra_rw [at_base a.pos,at_base a.neg]
  have hf := le_trans hh (le_fact _)
  exact distance_congr (.eqRefl _) hc.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den (unit_positive _) hf (error κ _ hκ (le_trans (unit_positive _) hf)))

#print axioms error
#print axioms close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailCentre
