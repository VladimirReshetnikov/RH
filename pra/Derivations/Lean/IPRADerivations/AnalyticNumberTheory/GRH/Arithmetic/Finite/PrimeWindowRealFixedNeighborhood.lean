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
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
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
open RetainedTaylorValueLipschitz (cap name_distance)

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
  have hQ := Common.one_le_mul M M hM' hM'
  have hB := positive_product (num 8) Q (Common.one_le_succ (num 7)) hQ
  have hE := positive_product (num 16) Q (Common.one_le_succ (num 15)) hQ
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ hE (le_add_right one (cap Q zero))
  have live := (ordinal_lookup M k o hM h4 hk ho h).andE₁
  have hSquare := low_square M k o hM h4 hk ho h
  have hWide : Γ ⊢[PRAAx] le one (num 32*one) :=
    le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 31))
  have h4Wide : Γ ⊢[PRAAx] le one (num 4*one) :=
    le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 3))
  have hz : Γ ⊢[PRAAx] source Q j zero z :=
    vertex_source Q j zero one zero one zero hQ live (le_refl _) hWide h4Wide (zero_le _) (zero_le _)
  have hw : Γ ⊢[PRAAx] source Q j zero w :=
    vertex_source Q j zero S H i r hQ live hS hl hr hOrd (le_congr (.eqRefl _) (zero_add (num 8)).eqSymm hH)
  have dist := name_distance s Q j zero z w D hz hw hD near
  have cost : Γ ⊢[PRAAx] le (cap Q zero*E) (one*D) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (mul_le_mul_left E (le_add_left (cap Q zero) one))
  have first : Γ ⊢[PRAAx] distanceBounded A U one E :=
    distance_radius_mono _ _ _ _ _ _ hD hE cost (distance_symmetric _ _ _ _ hD dist)
  have eq := cross_diagonal_at s (cross_vertex M k o J S H i r hM h4 hk ho h hS hl hr hOrd hH)
  have pay : Γ ⊢[PRAAx] le (two*E) (one*unit s) :=
    le_congr (by dsimp only [E,Q]; ipra_ring) (one_mul _).eqSymm
      (le_trans (binary_length_correct (num 32*Q)).andE₁ (unit_monotone (le_trans (le_add_left _ _) hs)))
  have second : Γ ⊢[PRAAx] distanceBounded U V one E :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive s) hE pay (distance_symmetric _ _ _ _ (unit_positive s) eq)
  have error : Γ ⊢[PRAAx] distanceBounded A V one B :=
    distance_radius_mono _ _ _ _ _ _ hE hB (le_of_eq_add (d := zero) (by dsimp only [B,E,Q]; ipra_ring))
      (distance_triangle_same _ _ _ _ _ _ hE first second)
  have margin := center_lower Q j zero s (Common.pos_of_one_le hQ) live hSquare
    (le_trans (le_add_right _ _) hs)
  exact lower_after_error A V one one B (le_refl _) hB (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) margin) error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealFixedNeighborhood
