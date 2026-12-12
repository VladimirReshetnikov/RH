import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealCharacterTaylor
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealAxisCenter

/-! The near-one real-character margin and precision are uniform in the
original exponent (k). -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealFixedNeighborhood

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialReference (unit_monotone)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open PrimeWindowRealCharacterTaylor (cross_vertex low_square)
open PrimeWindowRealDescendedPacket (lowOrdinal ordinal_lookup)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedCenterVertexCollar (vertex_source)
open RetainedEulerCenterReadback (lipschitz)
open RetainedRealAxisCenter (centerClock centerData center_lower)
open RetainedTaylorEvaluationName (data nameF source)
open RetainedTaylorValueLipschitz (name_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- The inverse radius depends only on (M^2), at height zero. -/
def radiusDenominator (M : PTm n) : PTm n := num 16*(M*M)*lipschitz (M*M) zero

/-- All sample, phase, and transport errors are paid at this fixed clock. -/
def observationClock (M : PTm n) : PTm n := centerClock (M*M)+binaryLength (num 32*(M*M))

/-- On the actual chart at modulus (M^k), every admitted rational
near-one sample has norm at least (1/(8M^2)). The radius and the
required precision depend only on (M). -/
theorem fixed_lower (M k o J s S H i r : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hs : Γ ⊢[PRAAx] le (observationClock M) s)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hOrd : Γ ⊢[PRAAx] le r (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (num 8))
    (near : Γ ⊢[PRAAx] distanceBounded (centeredVertex zero S H i r)
      (centeredVertex zero one zero one zero) one (radiusDenominator M)) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (data (pw M k) o J (centeredVertex J S H i r))) one (num 8*(M*M)) := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let B := num 8*Q
  let E := num 16*Q
  let D := radiusDenominator M
  let z : PTm n := centeredVertex zero one zero one zero
  let w := centeredVertex zero S H i r
  let A := ap2 nameF s (centerData Q j zero)
  let U := ap2 nameF s (data Q j zero w)
  let V := ap2 nameF s (data P o J (centeredVertex J S H i r))
  have hM' := le_of_lt hM
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos using [D, radiusDenominator, lipschitz]
  have live := (ordinal_lookup M k o hM h4 hk ho h).andE₁
  have hSquare := low_square M k o hM h4 hk ho h
  have hz : Γ ⊢[PRAAx] source Q j zero z :=
    vertex_source Q j zero one zero one zero hQ live (le_refl _) (by ipra_le!) (by ipra_le!) (zero_le _) (zero_le _)
  have hw : Γ ⊢[PRAAx] source Q j zero w :=
    vertex_source Q j zero S H i r hQ live hS hl hr hOrd (by ipra_le! with [hH])
  have dist := distance_symmetric _ _ _ _ hD (name_distance s Q j zero z w D hz hw hD near)
  have first : Γ ⊢[PRAAx] distanceBounded A U one E := by
    ipra_radius_mono dist using [D, radiusDenominator, lipschitz, E]
  have eq := distance_symmetric _ _ _ _ (by ipra_pos)
    (cross_diagonal_at s (cross_vertex M k o J S H i r hM h4 hk ho h hS hl hr hOrd hH))
  have hpay := le_trans (binary_length_correct (num 32 * Q)).andE₁ (unit_monotone (le_trans (le_add_left _ _) hs))
  have second : Γ ⊢[PRAAx] distanceBounded U V one E := by ipra_radius_mono eq with [hpay] using [E, Q]
  have sum : Γ ⊢[PRAAx] distanceBounded A V two E := by ipra_metric_chain [first, second]
  have error : Γ ⊢[PRAAx] distanceBounded A V one B := by ipra_radius_mono sum using [B, E, Q]
  have margin := center_lower Q j zero s (Common.pos_of_one_le hQ) live hSquare (le_trans (le_add_right _ _) hs)
  exact lower_after_error A V one one B (le_refl _) (by ipra_pos)
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) margin) error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealFixedNeighborhood
