import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar

/-! Transfer the fixed-conductor real margin to nearby rational evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealNearOne

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open PrimeWindowRealAxisCenter (fixed_center_lower)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedCenterVertexCollar (vertex_source)
open RetainedEulerCenterReadback (lipschitz)
open RetainedRealAxisCenter (centerData centerMarginClock)
open RetainedTaylorEvaluationName (data nameF source)
open RetainedTaylorValueLipschitz (cap name_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- The direct radius obtained by paying the Lipschitz constant
of the original retained chart against the fixed real margin. -/
def directRadiusDenominator (M k J : PTm n) : PTm n := num 8*(M*M)*lipschitz (pw M k) J

/-- The genuine Taylor name is uniformly bounded away from zero throughout
the direct rational neighborhood of the real center. -/
theorem direct_lower (M k o J s w : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hs : Γ ⊢[PRAAx] le (centerMarginClock (pw M k) (M*M)) s)
    (hw : Γ ⊢[PRAAx] source (pw M k) o J w)
    (near : Γ ⊢[PRAAx] distanceBounded w (centeredVertex J one zero one zero) one
      (directRadiusDenominator M k J)) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (data (pw M k) o J w)) one (num 8*(M*M)) := by
  let P := pw M k
  let Q := M*M
  let B := num 8*Q
  let D := directRadiusDenominator M k J
  let z := centeredVertex J one zero one zero
  let V := ap2 nameF s (centerData P o J)
  let U := ap2 nameF s (data P o J w)
  have hM' := le_of_lt hM
  have hB := positive_product (num 8) Q (Common.one_le_succ (num 7)) (Common.one_le_mul M M hM' hM')
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ hB (le_add_right one (cap P J))
  have hWide : Γ ⊢[PRAAx] le one (num 32*one) :=
    le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 31))
  have h4Wide : Γ ⊢[PRAAx] le one (num 4*one) :=
    le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 3))
  have hz : Γ ⊢[PRAAx] source P o J z :=
    vertex_source P o J one zero one zero (pw_one_le hM' k) ho (le_refl _) hWide h4Wide (zero_le _) (zero_le _)
  have distance := name_distance s P o J z w D hz hw hD near
  have cost : Γ ⊢[PRAAx] le (cap P J*B) (one*D) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm (mul_le_mul_left B (le_add_left (cap P J) one))
  have err : Γ ⊢[PRAAx] distanceBounded V U one B :=
    distance_radius_mono _ _ _ _ _ _ hD hB cost (distance_symmetric _ _ _ _ hD distance)
  exact lower_after_error V U one one B (le_refl _) hB
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (fixed_center_lower M k o J s hM h4 hk ho h hs)) err

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealNearOne
