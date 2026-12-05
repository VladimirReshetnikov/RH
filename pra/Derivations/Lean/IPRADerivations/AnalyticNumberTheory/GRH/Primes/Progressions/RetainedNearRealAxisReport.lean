import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ThreeRealCharacterReport
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedVerticalVertexDistance

/-! An axis floor of 1/32 clears a whole vertical interval about
each original real column, at the originally prescribed precision. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNearRealAxisReport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open QuadraticRightBoxGrid (centeredVertex)
open PrincipalPoleOrdinateFloor (height)
open RetainedAxisReportCollar (axisSelected)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open RetainedReportVertexMinimum (minimumAt)
open GeneratedVertexNormSamples (values_succ)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RetainedTaylorEvaluationName (scheduled clock)
open RetainedTaylorValueLipschitz (cap scheduled_distance)
open GeneratedExponentTables (count)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (q J : PTm n) := num 64*(one+cap q J)

/-- The signed row width for a real-axis floor of 1/B. -/
def scaledWidth (q J B : PTm n) := two*B*(one+cap q J)

theorem scaled_at_32 (q J : PTm n) : Γ ⊢[PRAAx] scaledWidth q J (num 32) ≐ width q J := by
  dsimp only [scaledWidth,width]
  ipra_ring

theorem stored_scaled (q o J S H i j k B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] le one q) (live : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (band : Γ ⊢[PRAAx] le (scaledWidth q J B*height j (S*H)) S)
    (axis : Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J S H i (S*H))) one B) :
    Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J S H i j)) one (two*B) := by
  let a := centeredVertex J S H i (S*H)
  let z := centeredVertex J S H i j
  let X := scheduled q o J k a
  let Y := scheduled q o J k z
  let W := scaledWidth q J B
  have hW := positive_product (Γ := Γ) (two*B) (one+cap q J) (positive_product two B Common.one_le_two hB) (le_add_right _ _)
  have p := RetainedVerticalVertexDistance.signed_distance J S H i j (S*H) hS
  have near : Γ ⊢[PRAAx] distanceBounded z a one W := distance_radius_mono z a _ S one W hS hW
    (le_congr (mul_comm _ _) (one_mul S).eqSymm band) p
  have hj₀ : Γ ⊢[PRAAx] le (S*H) (two*(S*H)) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)
  have srcA := RetainedCenterVertexCollar.vertex_source q o J S H i (S*H) hq live hS hl hr hj₀ hH
  have srcZ := RetainedCenterVertexCollar.vertex_source q o J S H i j hq live hS hl hr hj hH
  have bound := distance_symmetric Y X (cap q J) W hW (scheduled_distance q o J k a z W srcA srcZ hW near)
  have d := positive_product (Γ := Γ) two B Common.one_le_two hB
  have pay : Γ ⊢[PRAAx] le (cap q J*(two*B)) ((one*one)*W) :=
    le_of_eq_add (d := two*B) (by dsimp only [W,scaledWidth]; ipra_ring)
  exact lower_after_relative_error X Y one B one hB (le_refl one) axis (distance_radius_mono X Y _ W _ _ hW d pay bound)

theorem stored (q o J S H i j k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (live : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (band : Γ ⊢[PRAAx] le (width q J*height j (S*H)) S)
    (axis : Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J S H i (S*H))) one (num 32)) :
    Γ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J S H i j)) one (num 64) := by
  have refined := stored_scaled q o J S H i j k (num 32) (Common.one_le_succ (num 31)) hq live hS hl hr hj hH
    (le_congr (congrMul (scaled_at_32 q J).eqSymm (.eqRefl _)) (.eqRefl _) band) axis
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) refined

theorem minimum_from_axis (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let o := axisSelected q J L S i j
    let k := prescribedStage q J L
    let Δ := lt zero (count q) :: Γ
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (width q J*height j (S*H)) S) →
    ((Δ ⊢[PRAAx] lt o (count q)) → (Δ ⊢[PRAAx] le (clock (num 8)) k) →
      (Δ ⊢[PRAAx] lower (scheduled q o J k (centeredVertex J S H i (S*H))) one (num 32))) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q L H) S H i j) := by
  intro J L H o k Δ hj band axis
  let z := centeredVertex J S H i j
  have enough := RetainedAxisReportPrecision.precision_pays_with_slack q y N (num 8) hq
    (le_of_eq_add (d := num 142) (by ipra_ring))
  have stage : Γ ⊢[PRAAx] le (num 8+num 539) (precisionExponentT q L H) := le_trans
    (le_of_eq_add (d := binaryLength (num 8*(two*RetainedNonrealAxisCenter.shift q J J))) (by ipra_ring)) enough
  have radius : Γ ⊢[PRAAx] le (num 8*num 32 : PTm n) (unit (num 8)) :=
    le_congr (.eqRefl _) (pw_numeral 2 8).eqSymm (le_of_eq_add (d := zero) (by ipra_ring))
  have paid := (RetainedReportRateFloor.counted_budget q J L (num 8) (num 32) radius stage).andE₁
  apply RetainedReportRateFloor.minimum_of_selected_floor q J L S i j (num 8) (num 32) (Common.one_le_succ (num 31)) radius stage
  refine .impI ?_
  have live : Δ ⊢[PRAAx] lt o (count q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have result := stored q o J S H i j k hq.wk live hS.wk hl.wk hr.wk hj.wk (le_refl _) band.wk (axis live paid.wk)
  exact lower_congr (values_succ q J k z o live).eqSymm (.eqRefl _) (by ipra_ring) result

/-- Modulus three is certified on the full horizontal interval
from one half to four throughout an explicit positive vertical band. -/
theorem three (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) (half : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let q : PTm n := num 3
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] le j (two*(S*H))) → (Γ ⊢[PRAAx] le (width q J*height j (S*H)) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro q J H hj band
  apply minimum_from_axis q y N S i j (Common.one_le_succ two) hS (by ipra_le sl half + 30*sl (zero_le i)) hr hj band
  intro live paid
  exact ThreeRealCharacterName.stored_lower _ J S H i (S*H) _ live hS.wk half.wk hr.wk (.eqRefl _) (le_refl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNearRealAxisReport
