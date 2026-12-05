import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedEulerCenterReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar

/-! On the real-part-one line, two different Taylor charts share the
same raw Dirichlet sample immediately to the right. This gives a
quantitative transfer of any certified lower margin between the charts. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCenterChartAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (positive_product)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open RetainedEulerCenterReadback (center shifted lipschitz)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The right-hand displacement is chosen after both chart radii. -/
def shift (q A J B : PTm n) := two*B*(lipschitz q A+lipschitz q J)

theorem center_transfer (t q o A J S H j B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hA : Γ ⊢[PRAAx] le H (A+num 8))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hB : Γ ⊢[PRAAx] le one B)
    (ht : Γ ⊢[PRAAx] le (binaryLength (two*shift q A J B)) t)
    (source : Γ ⊢[PRAAx] lower (center t q o A S H j) one B) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) one (two*B) := by
  let E := shift q A J B
  let L := lipschitz q A
  let K := lipschitz q J
  let F := shifted t q o S H j E
  let U := center t q o A S H j
  let V := center t q o J S H j
  have twoB := positive_product _ _ Common.one_le_two hB
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ twoB
    (le_trans (le_add_right one _) (le_add_right L K))
  have mesh := le_trans (binary_length_correct (two*E)).andE₁ (GaussianExponentialReference.unit_monotone ht)
  have a := RetainedNearOneVertex.shifted_to_center t q o A S H j E hq ho hS hE hj hA mesh
  have b := RetainedNearOneVertex.shifted_to_center t q o J S H j E hq ho hS hE hj hJ mesh
  have e := distance_triangle_same U F V L K E hE (distance_symmetric F U L E hE a) b
  have clean := distance_radius_mono U V (L+K) E (one*one) (two*B) hE twoB
    (le_of_eq_add (d := zero) (by dsimp only [E,shift,L,K]; ipra_ring)) e
  exact lower_after_relative_error U V one B one hB (le_refl one) source clean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCenterChartAgreement
