import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonKernelMean

/-! # Read back an active chart point through the counted query -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorPhysicalQuery

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul canonical ofGaussian represents canonical_unique represents_congr represents_rescale)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalMetric (bounded)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_multiply radius_congr)
open GaussianRationalCoefficientRecursion (inversePoint)
open CountedDiskMercatorFactor (circleRadius chartPoint)
open CountedDiskPoissonKernelMean (query)
open ComplexLogarithmRemainder (oneCode scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Convert an active chart point into the argument of the counted query. -/
def queryInput (w : PTm n) : PTm n := qmul (radiusPoint (num 15) one) w

theorem query_input_bound (w : PTm n) (hw : Γ ⊢[PRAAx] bounded w (num 4) (num 5)) :
    Γ ⊢[PRAAx] bounded (queryInput w) (num 12) one := by
  have old := bounded_product_one_left (Common.one_le_succ (num 4))
    (radius_bounded (num 15) one (le_refl one)) hw
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (Common.one_le_succ (num 4)) (le_refl one)
    (le_congr (by ipra_ring) (by ipra_ring) (le_refl (num 60))) old

/-- Exact cancellation of both chart dilations gives back the original point. -/
theorem query_readback (w : PTm n) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] chartPoint (query (queryInput w)) ≐ w := by
  let r : PTm n := circleRadius
  let s : PTm n := radiusPoint one (num 14)
  let a : PTm n := radiusPoint (num 15) one
  have h14 : Γ ⊢[PRAAx] le one (num 14) := Common.one_le_succ (num 13)
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have h210 : Γ ⊢[PRAAx] le one (num 15*num 14) :=
    GaussianRationalHorner.positive_product _ _ h15 h14
  have factor : Γ ⊢[PRAAx] qmul (qmul r s) a ≐ qone :=
    (qmul_congr (radius_multiply (num 14) (num 15) one (num 14) h15 h14) (.eqRefl a)).eqTrans
      ((radius_multiply _ _ (num 15) one h210 (le_refl one)).eqTrans
        ((radius_congr (by ipra_ring) (by ipra_ring)).eqTrans
          (GaussianRationalTravelScaling.diagonal_point (num 15*num 14) h210)))
  change Γ ⊢[PRAAx] qmul r (qmul (qmul a w) s) ≐ w
  exact (qmul_congr (.eqRefl r) (qmul_commutative (qmul a w) s)).eqTrans
    ((qmul_associative r s (qmul a w)).eqSymm.eqTrans
      ((qmul_associative (qmul r s) a w).eqSymm.eqTrans
        ((qmul_congr factor (.eqRefl _)).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right w hw)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorPhysicalQuery
