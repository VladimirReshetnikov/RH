import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorSecant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkRootSums

/-! The nonprincipal logarithmic derivative on a sufficiently late table
just to the right of one agrees with the early split root sum at one.
The clock of the early table pays for two value samples on the secant. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorRetained

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint)
open FarRightSums (ownRoots ownTable)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_pair)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GeneratedExponentTables (count)
open KappaLinkCollar (marginIndex collar_scheduled pole_scheduled)
open KappaLinkRootSums (own_log_derivative_at_one tableCost)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderPrincipalRealLogDerivative (center_on_mesh from_pole_increment)
open PrimeRemainderRetainedCenterCofinality (center_admitted)
open PrimeRemainderRetainedRealChart (stepCost vertex)
open PrimeRemainderRetainedRealLogDerivative (logDerivative)
open RetainedLocalAxisMargin (denominator denominator_positive radiusDenominator radius_positive)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedTaylorEvaluationName (clock scheduled later_observation)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)
open RHContourAnchorSecant (reverse reverse_bound reverse_step reverse_inverse)
open RightGridVertexTranslation (centered_vertex_inner_disk)
open SplitLogDerivModel (logValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def collar (q J : PTm n) := num 4*radiusDenominator q J
def cost (q J : PTm n) :=
  RHContourAnchorSecant.error (stepCost q J) (derivativeCap q J) (num 8*denominator q)+tableCost q J

theorem step (J b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qsub (vertex J (b+one) b) (polePoint J) ≐ radiusPoint one b :=
  (qsub_congr (.eqRefl _) (center_on_mesh J b hb)).eqTrans (from_pole_increment J b one hb)

theorem admitted (J b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let w := vertex J (b+one) b
    Γ ⊢[PRAAx] canonical w ⋏ bounded w (innerNumerator J) (num 128) := by
    intro w
    have left : Γ ⊢[PRAAx] le b (num 32*(b+one)) := by ipra_le!
    have right : Γ ⊢[PRAAx] le (b+one) (num 4*b) := by ipra_le! with [hb]
    have disk := centered_vertex_inner_disk J b zero (b+one) zero hb left right (zero_le _) (zero_le _)
    exact .andI (canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb))
      (equivalent_inner_radius J w disk)

private theorem same_point (q o J x k l s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hx : Γ ⊢[PRAAx] canonical x ⋏ bounded x (innerNumerator J) (num 128))
    (hk : Γ ⊢[PRAAx] le (clock s) k) (hl : Γ ⊢[PRAAx] le (clock s) l) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J l x) (scheduled q o J k x) two (unit s) := by
  have src := hq.andI (ho.andI hx)
  have pos := unit_positive (Γ := Γ) s
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ pos (later_observation s l q o J x src hl)
      (distance_symmetric _ _ _ _ pos (later_observation s k q o J x src hk)))

theorem against_roots (q o J k l h r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (near : Γ ⊢[PRAAx] le (collar q J) (unit h))
    (past : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (hk : Γ ⊢[PRAAx] le (clock (h+h)) (succ k))
    (hl : Γ ⊢[PRAAx] le (succ k) l) (hr : Γ ⊢[PRAAx] le r h) :
    let b := unit h
    let R := ownRoots q o J k
    Γ ⊢[PRAAx] distanceBounded (logDerivative q o J l (b+one) b)
      (rootSum R (length R) (polePoint J)) (cost q J) (unit r) := by
  intro b R
  let z := polePoint J
  let w := vertex J (b+one) b
  have hb := unit_positive (Γ := Γ) h
  have pos := Common.pos_of_one_le hq
  have hz := center_admitted (Γ := Γ) J
  have hw := admitted J b hb
  have dz := step J b hb
  have early := scheduled_derivative_error_at_step q o J (succ k) z w _ _ b pos ho hb hz hw dz
    (radius_bounded one b hb) (inverse_radius one b (le_refl _) hb)
  have late := reverse _ _ _ _ _ (scheduled_derivative_error_at_step q o J l w z _ _ b
    pos ho hb hw hz (reverse_step _ _ _ dz) (reverse_bound _ hb) (reverse_inverse _ hb))
  have δ : Γ ⊢[PRAAx] distanceBounded w z one b :=
    bound_congr dz.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one b hb)
  have small : Γ ⊢[PRAAx] le one (collar q J) := by
    ipra_le! with [radius_positive (Γ := Γ) q J] using [collar]
  have floor := collar_scheduled q o J w l hq ho hw
    (distance_congr (.eqRefl _) (pole_point_eq_vertex J) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_den small near δ)) (le_trans past hl)
  have hB : Γ ⊢[PRAAx] le one (num 8*denominator q) := by
    ipra_le! with [denominator_positive (Γ := Γ) q]
  have close : Γ ⊢[PRAAx] distanceBounded (logDerivative q o J l (b+one) b)
      (logValue (ownTable q o J k) z)
      (RHContourAnchorSecant.error (stepCost q J) (derivativeCap q J) (num 8*denominator q)) b :=
    RHContourAnchorSecant.compare _ _ _ _ _ _ _ _ _ _ _ hb hB
      (le_congr (pw_add two h h) (.eqRefl _) (le_refl _))
      (pole_scheduled _ _ _ _ hq ho past) floor
      (scheduled_derivative_bounded _ _ _ _ _ pos ho hz.andE₂) early late
      (same_point q o J z _ _ _ pos ho hz hk (le_trans hk hl))
      (same_point q o J w _ _ _ pos ho hw hk (le_trans hk hl))
  have rk : Γ ⊢[PRAAx] le r (succ k) := by ipra_le! with [hr,hk] using [clock]
  have ur := unit_positive (Γ := Γ) r
  exact distance_triangle_same _ _ _ _ _ _ ur
    (distance_radius_mono_den ur (unit_monotone hr) close)
    (distance_radius_mono_den ur (unit_monotone rk) (own_log_derivative_at_one q o J k hq ho past))

#print axioms against_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorRetained
