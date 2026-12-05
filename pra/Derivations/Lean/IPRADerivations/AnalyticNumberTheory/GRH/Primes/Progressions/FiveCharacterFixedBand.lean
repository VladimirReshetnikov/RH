import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FiveCharacterName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.FourUnitFixedBandReport

/-! At modulus five every original active column is cleared on a
fixed near-real band and for all signed offsets up to 2^404 steps. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterFixedBand
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRootSchedule (binaryLength)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRightGridFormula (denominatorT firstT)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open RetainedReportVertexMinimum (minimumAt)
open RetainedNearRealAxisReport (scaledWidth)
open RetainedAxisReportCollar (axisSelected)
open RetainedTaylorEvaluationName (clock scheduled)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedVertexNormSamples (values_succ)
open GeneratedExponentTables (count)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On the literal fixed-chart band the scheduled modulus-five sample
has a 1/2048 floor at every active real part and signed ordinate. -/
theorem stored (o J k S H i j : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 5)))
    (hk : Γ ⊢[PRAAx] le (clock (num 14)) k) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S))
    (band : Γ ⊢[PRAAx] le (scaledWidth (num 5) zero (num 512)*height j (S*H)) S) :
    Γ ⊢[PRAAx] lower (scheduled (num 5) o J k (centeredVertex J S H i j)) one (num 2048) :=
  FourUnitFixedBandReport.stored 5 1 3 FourUnitCharacterCertificates.five o J k S H i j ho hk hS half right band

theorem minimum (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let q : PTm n := num 5
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] le (scaledWidth q zero (num 512)*height j (S*H)) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) :=
  FourUnitFixedBandReport.minimum 5 1 3 FourUnitCharacterCertificates.five y N S i j hS half right

theorem width_bound : Γ ⊢[PRAAx] le (scaledWidth (num 5 : PTm n) zero (num 512)) (unit (num 131)) := by
  let q : PTm n := num 5
  have fit := SmallCharacterExactWidth.small_width_bound (Γ := Γ) q
    (le_of_eq_add (d := two) (by dsimp only [q]; ipra_ring))
  have scale : Γ ⊢[PRAAx] num 16*unit (num 127 : PTm n) ≐ unit (num 131) :=
    (congrMul (pw_numeral 2 4).eqSymm (.eqRefl _)).eqTrans
      ((pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
  exact le_congr (by dsimp only [scaledWidth,RetainedNearRealAxisReport.width]; ipra_ring) scale
    (mul_le_mul_left (num 16) fit)

theorem first_rows (y N i j : PTm n) :
    let q : PTm n := num 5
    let J := reportJT q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (height j (S*H)) (unit (num 404))) → (Γ ⊢[PRAAx] minimumAt q J D S H i j) := by
  intro q J H L D S left right row
  have hq : Γ ⊢[PRAAx] le one q := Common.one_le_succ (num 4)
  have e : Γ ⊢[PRAAx] unit (num 131)*unit (num 404) ≐ unit (num 127)*unit (num 408) :=
    (pw_add two _ _).eqSymm.eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two _ _))
  have budget := le_congr e.eqSymm (.eqRefl _) (SmallCharacterExactWidth.grid_budget q y N hq)
  have band := le_trans (Common.mul_le_mul width_bound row) budget
  have pos := PrincipalRightGridFormula.denominator_positive q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (unit_positive _)
  exact minimum y N S i j pos (PrincipalRightGridFormula.denominator_le_of_active q L H D i left) right band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterFixedBand
