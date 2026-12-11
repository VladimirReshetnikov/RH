import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinFactor

/-! A single set of grid guards works for both the contour and the
seed disk. The former uses the positive kernel and the latter the
named power in the prime sum. Neither guard refers to the point. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (reversed_difference distance_congr distance_symmetric
  distance_radius_mono_den)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceLogNode (log_against_name)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open RHContourMellinFactor (exponent_read factor_error residual)
open RHContourMellinTaylor (logCost order power_distance)
open RHContourMellinWindow (logNode realKernel)
open RationalArgmin (rationalLE)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

def bits (x : PTm n) := monus (scalarAt g.logClock x) (scalarAt g.gridClock x)

def ready (N x d M L m : PTm n) : Fm PTm n :=
  le (nodeNum g N x) (pw two L*nodeDen g x) ⋏
  le (meshScale g x*(nodeNum g N x+nodeDen g x)) (scalarAt g.source.horizon x) ⋏
  le (logCost M L m) (unit (bits g x)) ⋏
  le (order M L m) d

ipra_subst bits [subst_scalarAt]
ipra_subst ready [meshScale,PrimeRemainderDyadicCutoffBound.meshFactor,subst_scalarAt]

theorem log_bound (i x L : PTm n)
    (h : Γ ⊢[PRAAx] le (nodeNum g i x) (pw two L*nodeDen g x)) :
    Γ ⊢[PRAAx] bounded (logNode g i x) L one := by
  have hm : Γ ⊢[PRAAx] le one (meshScale g x) :=
    Common.one_le_mul _ _ (by ipra_le!) (unit_positive _)
  have cap := DensityUpperCap.fractional_log_cap _ _ _ (Products.fact (scalarAt g.source.horizon x))
    L (unit_positive _) hm h
  exact DensityUpperCap.radius_cap _ _ _ _ (GammaEulerMesh.factorial_positive _) (le_refl _)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) cap)

theorem point_distance (N i x d M L m z B p c : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d M L m) (hi : Γ ⊢[PRAAx] lt i N)
    (hB : Γ ⊢[PRAAx] le one B) (hp : Γ ⊢[PRAAx] le m p)
    (hc : Γ ⊢[PRAAx] bounded c M one) (eq : Γ ⊢[PRAAx] coefficient z B ≐ c) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum (qmul c (logNode g i x)) d)
      (point p z B (nodeNum g i x) (nodeDen g x)) (num 5) (unit m) := by
  unfold ready at grid
  ipra_rcases grid as ⟨nodes,horizon,log,degree⟩
  have ha : Γ ⊢[PRAAx] le (nodeDen g x) (nodeNum g i x) := le_add_right _ _
  have hi' : Γ ⊢[PRAAx] le (nodeNum g i x) (nodeNum g N x) :=
    add_le_add_left _ (add_le_add_left _ (le_of_lt hi))
  have hH := le_trans (mul_le_mul_left _ (add_le_add_right _ hi')) horizon
  have near := log_against_name _ _ _ _ ha hH
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have bound := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) hc
  exact distance_congr (sum_index_congr scalarBody (.eqRefl _) (qmul_congr eq (.eqRefl _)))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (power_distance z B _ _ M L _ d _ p m (.andI hB (.andI (le_trans hb ha) hb)) bound
      (log_bound g i x L (le_trans hi' nodes)) near log degree hp)

/-- Compare with the positive real kernel before summing absolute values. -/
theorem real_distance (N i x d M L m C E p r0 z : PTm n)
    (grid : Γ ⊢[PRAAx] ready g N x d M L m) (hi : Γ ⊢[PRAAx] lt i N)
    (hp : Γ ⊢[PRAAx] le m p) (hE : Γ ⊢[PRAAx] le one E)
    (hz : Γ ⊢[PRAAx] bounded (qsub z r0) M one)
    (low : Γ ⊢[PRAAx] rationalLE (fraction (two*C+one) (two*E)) (fstT (qsub z r0))) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum (qmul (qsub r0 z) (logNode g i x)) d)
      (qmul (residual p (qsub z r0) (nodeNum g i x) (nodeDen g x) (two*C+one) (two*E))
        (realKernel g i x p C E)) (num 11) (unit m) := by
  let u := qnegative (qsub z r0)
  have eq := reversed_difference (Γ := Γ) z r0
  have hc := bound_congr eq (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl _) hz)
  have h := point_distance g N i x d M L m (shifted (rawGaussian u) (rawDen u)) (rawDen u)
    p _ grid hi (raw_den_positive _) hp hc ((exponent_read u (qnegative_canonical _)).eqTrans eq)
  have hW : Γ ⊢[PRAAx] le one (two*E) := by ipra_le! with [hE]
  have k := factor_error p (qsub z r0) (nodeNum g i x) (nodeDen g x) (two*C+one) _
    (unit_positive _) (le_add_right _ _) hW low
  have a := distance_radius_mono_den (unit_positive m) (unit_monotone hp)
    (distance_symmetric _ _ _ _ (unit_positive p) k)
  ipra_metric_chain [h,a]

#print axioms log_bound
#print axioms point_distance
#print axioms real_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinGrid
