import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedNonzeroOrdinateCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRateFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget

/-! Read the off-axis margin at the actual selected retained report slot.
A single counted-stage inequality pays the original stored polynomial
and the logarithm. No character, squared character, or minimizing slot
has to be supplied to the checker. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOffAxisReportCollar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalLowerBounds (lower)
open GaussianRationalHorner (positive_product)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (samples values)
open QuadraticRightBoxGrid (centeredVertex)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalRightGridFormula (samplingPrecisionT)
open RetainedEulerCenterReadback (lipschitz)
open RetainedReportVertexMinimum (minimumAt slotScore)
open RetainedReportRateFloor (counted_budget_at_radius minimum_of_selected_floor)
open PrincipalPoleOrdinateFloor (height)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open RetainedCenterVertexCollar (vertex_source stored_collar)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This is the smallest translated chart index whose top bound is
twice the original chart height J+8. -/
def doubledChart (J : PTm n) := two*J+num 8

def shift (q J R : PTm n) := RetainedNonzeroOrdinateCollar.denominator q J (doubledChart J) (J+num 8) R

def precisionPays (q J L R : PTm n) : Fm PTm n :=
  le (binaryLength (num 8*(two*shift q J R))+num 539) (precisionExponentT q L (J+num 8))

/-- The center also controls the original stored values to its right.
The collar bound implies the admission inequalities for the vertex. -/
private theorem stored_right (q o J J' S H i j R s k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le S i) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hord : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*H))))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k) :
    let E := RetainedNonzeroOrdinateCollar.denominator q J J' H R
    (Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s)) →
    (Γ ⊢[PRAAx] le (num 4*E*monus i S) S) →
    (Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J S H i j)) (succ o)) (lipschitz q J) (num 4*E)) := by
  intro E pay band
  let z := centeredVertex J S H S j
  let w := centeredVertex J S H i j
  let d := monus i S
  let c := RetainedNonzeroOrdinateCollar.centerClock q o J J' S H j R
  let t := maximum s c
  have hE := RetainedNonzeroOrdinateCollar.denominator_positive (Γ := Γ) q J J' H R
  have h4 : Γ ⊢[PRAAx] le one (num 4*E) := positive_product _ _ (Common.one_le_succ (num 3)) hE
  have id : Γ ⊢[PRAAx] S+d ≐ i := (eq_add_of_le hi).eqSymm
  have short : Γ ⊢[PRAAx] le d S :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right d h4)) band
  have left : Γ ⊢[PRAAx] le S (num 32*i) := by ipra_le sl hi + 31*sl (zero_le i)
  have right : Γ ⊢[PRAAx] le i (num 4*S) := by
    have e := natEq id
    ipra_le sl short + 2*sl (zero_le S) using linear_combination e
  have top : Γ ⊢[PRAAx] le S (num 4*S) := by ipra_le 3*sl (zero_le S)
  have mid : Γ ⊢[PRAAx] le S (num 32*S) := by ipra_le 31*sl (zero_le S)
  have vertex : Γ ⊢[PRAAx] centeredVertex J S H (S+d) j ≐ w := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _,.eqRefl _,.eqRefl _,id,.eqRefl _] using [ChangedLevelGridMesh.subst_centeredVertex]
  have dist := distance_congr vertex (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (RetainedNearOneVertex.abscissa_distance J S H S j d hS)
  have margin := RetainedNonzeroOrdinateCollar.center_lower t q o J J' S H j R hq ho hS hj hH hH' hR hord (maximum_right _ _)
  exact stored_collar q o J z w E s t k (vertex_source q o J S H S j hq ho hS mid top hj hH)
    (vertex_source q o J S H i j hq ho hS left right hj hH) hE (maximum_left _ _) hk pay
    (distance_radius_mono w z d S one (num 4*E) hS h4 (le_congr (mul_comm _ _) (one_mul _).eqSymm band) dist) margin

/-- All original vertices in the two-sided collar of an admitted height band
pass the selected logarithmic minimum test at the actual report precision. -/
theorem minimum (q J L S i j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) (hR : Γ ⊢[PRAAx] le one R)
    (hord : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*(J+num 8)))))
    (band : Γ ⊢[PRAAx] le (num 4*shift q J R*height i S) S)
    (budget : Γ ⊢[PRAAx] precisionPays q J L R) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let J' := doubledChart J
  let E := shift q J R
  let B := two*E
  let s := binaryLength (num 8*B)
  let k := prescribedStage q J L
  let D := resolutionT q L H
  let z := centeredVertex J S H i j
  let o := RationalArgmin.selected slotScore (pred (count q)) (samples q J (samplingPrecisionT D) z)
  have hE : Γ ⊢[PRAAx] le one E := RetainedNonzeroOrdinateCollar.denominator_positive q J J' H R
  have hB := positive_product _ _ Common.one_le_two hE
  have hs := (binary_length_correct (Γ := Γ) (num 8*B)).andE₁
  have hk := (counted_budget_at_radius q J L B budget).andE₁
  have pay : Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s) :=
    le_trans (le_of_eq_add (d := num 10*E) (by dsimp only [B]; ipra_ring))
      (le_trans hs (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit s) (le_add_right one _))))
  have cover : Γ ⊢[PRAAx] le (two*H) (J'+num 8) := le_of_eq_add (d := zero) (by dsimp only [J',doubledChart,H]; ipra_ring)
  apply minimum_of_selected_floor q J L S i j s B hB hs budget
  refine .impI ?_
  let Δ := lt zero (count q) :: Γ
  have live : Δ ⊢[PRAAx] lt o (count q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec slotScore _ _)
  have floor : Δ ⊢[PRAAx] lower (entry (values q J k z) (succ o)) (lipschitz q J) (num 4*E) := by
    have left : Γ ⊢[PRAAx] le (num 4*E*monus S i) S :=
      le_trans (mul_le_mul_left (num 4*E) (le_add_left (monus S i) (monus i S))) band
    have right : Γ ⊢[PRAAx] le (num 4*E*monus i S) S :=
      le_trans (mul_le_mul_left (num 4*E) (le_add_right (monus i S) (monus S i))) band
    refine (le_total (Γ := Δ) i S).orE ?_ ?_
    · exact RetainedNonzeroOrdinateCollar.stored_left q o J J' S H i j R s k hq.wk.wk live.wk hS.wk.wk
        Prf.hyp0 hj.wk.wk (le_refl _) cover.wk.wk hR.wk.wk hord.wk.wk hk.wk.wk pay.wk.wk left.wk.wk
    · exact stored_right q o J J' S H i j R s k hq.wk.wk live.wk hS.wk.wk
        Prf.hyp0 hj.wk.wk (le_refl _) cover.wk.wk hR.wk.wk hord.wk.wk hk.wk.wk pay.wk.wk right.wk.wk
  have h4 : Δ ⊢[PRAAx] le one (num 4*E) := positive_product _ _ (Common.one_le_succ (num 3)) hE.wk
  have want : Δ ⊢[PRAAx] le (one*(num 4*E)) (lipschitz q J*(two*B)) :=
    le_congr (by dsimp only [B]; ipra_ring) (.eqRefl _) (mul_le_mul_right (two*B) (le_add_right one _))
  exact PrincipalRawPoleSample.lower_weaken (entry (values q J k z) (succ o)) one (two*B)
    (lipschitz q J) (num 4*E) (positive_product _ _ Common.one_le_two hB.wk) h4 want floor

/-- The off-axis report test follows at every length above the explicit
chart-and-height threshold, on both sides of real part one. -/
theorem minimum_of_length (q J L S i j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (hR : Γ ⊢[PRAAx] le one R) (hord : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*(J+num 8)))))
    (band : Γ ⊢[PRAAx] le (num 4*shift q J R*height i S) S)
    (length : Γ ⊢[PRAAx] le (unit (binaryLength (num 8*(two*shift q J R))+num 539)) (num 128*L)) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j :=
  minimum q J L S i j R hq hS hj hR hord band (RetainedReportRadiusBudget.precision_pays_of_length _ _ _ _ length)

/-- The original vertex at real part one has zero horizontal distance. -/
theorem center_minimum (q J L S j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (hR : Γ ⊢[PRAAx] le one R) (hord : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*(J+num 8)))))
    (budget : Γ ⊢[PRAAx] precisionPays q J L R) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) S j :=
  minimum q J L S S j R hq hS hj hR hord
    (le_congr (mul_eq_zero_of_right ((congrAdd (monus_self S) (monus_self S)).eqTrans (zero_add zero))).eqSymm (.eqRefl _) (zero_le S)) budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOffAxisReportCollar
