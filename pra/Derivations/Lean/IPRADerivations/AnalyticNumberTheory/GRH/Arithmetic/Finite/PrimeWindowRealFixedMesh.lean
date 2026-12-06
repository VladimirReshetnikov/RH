import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealFixedNeighborhood
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance

/-! The fixed real neighborhood and its variation bound on the
original rational mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealFixedMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open PrimeWindowRealCharacterTaylor (cross_vertex)
open PrimeWindowRealDescendedPacket (lowOrdinal ordinal_lookup)
open PrimeWindowRealFixedNeighborhood (radiusDenominator observationClock fixed_lower)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedAxisGridDistance (withinAxis distance_to_axis)
open RetainedCenterVertexCollar (vertex_source)
open RetainedTaylorEvaluationName (data nameF)
open RetainedTaylorValueLipschitz (cap name_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- The lower bound follows directly from the squared natural radius
test at the actual coordinates. -/
theorem fixed_lower_at (M k o J s S H i r : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hs : Γ ⊢[PRAAx] le (observationClock M) s) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hOrd : Γ ⊢[PRAAx] le r (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (num 8))
    (near : Γ ⊢[PRAAx] withinAxis S H i r (radiusDenominator M)) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (data (pw M k) o J (centeredVertex J S H i r))) one (num 8*(M*M)) := by
  have hM' := le_of_lt hM
  have hQ := Common.one_le_mul M M hM' hM'
  have hD : Γ ⊢[PRAAx] le one (radiusDenominator M) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 15)) hQ) (le_add_right one _)
  exact fixed_lower M k o J s S H i r hM h4 hk ho h hs hS hl hr hOrd hH
    (distance_to_axis zero S H i r (radiusDenominator M) hS hD near)

/-- The original evaluated values have a fixed-level Lipschitz bound
when the name precision pays for the requested distance scale. -/
theorem fixed_variation (M k o J s S H i r j t D : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (num 32*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S)) (hr : Γ ⊢[PRAAx] le r (two*(S*H)))
    (hj₁ : Γ ⊢[PRAAx] le S (num 32*j)) (hj₂ : Γ ⊢[PRAAx] le j (num 4*S)) (ht : Γ ⊢[PRAAx] le t (two*(S*H)))
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] le (two*D) (unit s))
    (near : Γ ⊢[PRAAx] distanceBounded (centeredVertex zero S H i r) (centeredVertex zero S H j t) one D) :
    let P := pw M k
    Γ ⊢[PRAAx] distanceBounded
      (ap2 nameF s (data P o J (centeredVertex J S H i r)))
      (ap2 nameF s (data P o J (centeredVertex J S H j t))) (one+cap (M*M) zero+one) D := by
  let Q := M*M
  let l := lowOrdinal M k o
  let z := centeredVertex zero S H i r
  let w := centeredVertex zero S H j t
  have hM' := le_of_lt hM
  have hQ := Common.one_le_mul M M hM' hM'
  have live := (ordinal_lookup M k o hM h4 hk ho h).andE₁
  have chart := le_congr (.eqRefl _) (zero_add (num 8)).eqSymm hH
  have hz := vertex_source Q l zero S H i r hQ live hS hi₁ hi₂ hr chart
  have hw := vertex_source Q l zero S H j t hQ live hS hj₁ hj₂ ht chart
  have lo := name_distance s Q l zero w z D hw hz hD near
  have p := cross_diagonal_at s (cross_vertex M k o J S H i r hM h4 hk ho h hS hi₁ hi₂ hr hH)
  have q := cross_diagonal_at s (cross_vertex M k o J S H j t hM h4 hk ho h hS hj₁ hj₂ ht hH)
  have pay := le_congr (.eqRefl (two*D)) (one_mul (unit s)).eqSymm hs
  have e := distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD pay p
  have f := distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD pay
    (distance_symmetric _ _ _ _ (unit_positive s) q)
  exact distance_triangle_same _ _ _ _ _ _ hD (distance_triangle_same _ _ _ _ _ _ hD e lo) f

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealFixedMesh
