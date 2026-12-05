import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallCharacterExactWidth

/-! A certified four-unit period clears a fixed-height near-real band on
every active column, with a common dyadic width for moduli through fifteen. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitFixedBandReport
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

variable (modulus h middle : ℕ)

/-- On the literal fixed-chart band the scheduled original sample
has a 1/2048 floor at every active real part and signed ordinate. -/
theorem stored (g : FourUnitCharacterName.PeriodCertificate modulus h middle) (o J k S H i j : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num modulus)))
    (hk : Γ ⊢[PRAAx] le (clock (num 14)) k) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S))
    (band : Γ ⊢[PRAAx] le (scaledWidth (num modulus) zero (num 512)*height j (S*H)) S) :
    Γ ⊢[PRAAx] lower (scheduled (num modulus) o J k (centeredVertex J S H i j)) one (num 2048) := by
  have axis := FourUnitCharacterName.stored_lower modulus h middle g o zero S (num 8) i (S*num 8) k ho hS half right
    (.eqRefl _) (le_add_left _ _) (le_trans (le_of_eq_add (d := two) (by dsimp only [clock]; ipra_ring)) hk)
  have budget : Γ ⊢[PRAAx] le (((one+two)+(one+two))*(two*(two*num 512)) : PTm n) ((one*one)*unit (num 14)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl (one*one)) (pw_numeral 2 14)).eqSymm
      (le_of_eq_add (d := num 4096) (by ipra_ring))
  have endFloor := RetainedTwoResidueFixedBand.stored_of_axis (num modulus) o J k S H i j (num 14) (num 512)
    (Foundations.NumeralPrimes.num_le g.positive) ho hk hS half right (Common.one_le_succ (num 511)) budget band axis
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) endFloor

theorem minimum (g : FourUnitCharacterName.PeriodCertificate modulus h middle) (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let q : PTm n := num modulus
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] le (scaledWidth q zero (num 512)*height j (S*H)) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro q J H band
  let L := reportLT N
  let k := prescribedStage q J L
  let z := centeredVertex J S H i j
  let o := axisSelected q J L S i j
  have hq : Γ ⊢[PRAAx] le one q := Foundations.NumeralPrimes.num_le g.positive
  have enough := RetainedAxisReportPrecision.precision_pays_with_slack q y N (num 14) hq
    (Foundations.NumeralPrimes.num_le (by decide))
  have stage : Γ ⊢[PRAAx] le (num 14+num 539) (precisionExponentT q L H) := le_trans
    (le_of_eq_add (d := binaryLength (num 8*(two*RetainedNonrealAxisCenter.shift q J J))) (by ipra_ring)) enough
  have radius : Γ ⊢[PRAAx] le (num 8*num 1024 : PTm n) (unit (num 14)) :=
    le_congr (.eqRefl _) (pw_numeral 2 14).eqSymm (le_of_eq_add (d := num 8192) (by ipra_ring))
  have paid := (RetainedReportRateFloor.counted_budget q J L (num 14) (num 1024) radius stage).andE₁
  apply RetainedReportRateFloor.minimum_of_selected_floor q J L S i j (num 14) (num 1024)
    (Common.one_le_succ (num 1023)) radius stage
  refine .impI ?_
  let Δ := lt zero (count q) :: Γ
  have live : Δ ⊢[PRAAx] lt o (count q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have result := stored modulus h middle g o J k S H i j live paid.wk hS.wk half.wk right.wk band.wk
  exact lower_congr (values_succ q J k z o live).eqSymm (.eqRefl _) (by ipra_ring) result

/-- The largest modulus in the four supported instances is twelve;
the same object-numeral certificate works up to fifteen. -/
theorem width_bound (q : PTm n) (fit : Γ ⊢[PRAAx] le (succ q) (num 16)) :
    Γ ⊢[PRAAx] le (scaledWidth q zero (num 512)) (unit (num 132)) := by
  let A := QuarticTaylorCoefficientProgram.anchor (zero : PTm n)
  let R := RetainedTaylorDegreeBudget.outerNumerator (zero : PTm n)
  have coeff := mul_le_mul_right (num 1024*(unit (num 11)*pw (succ A) two)*(R*R)*(R+one)) fit
  have mono : Γ ⊢[PRAAx] le (scaledWidth q zero (num 512)) (num 16*RetainedNearRealAxisReport.width (num 15) zero) := by
    dsimp only [scaledWidth,RetainedNearRealAxisReport.width,RetainedTaylorValueLipschitz.cap,
      RetainedTaylorDegreeBudget.magnitude,unit,A,R] at *
    ipra_le sl coeff
  have numeric : Γ ⊢[PRAAx] le (num (16*SmallCharacterExactWidth.literal 15) : PTm n) (num (2^132)) :=
    Foundations.NumeralPrimes.num_le (by decide)
  have val := (congrMul (.eqRefl (num 16 : PTm n)) (SmallCharacterExactWidth.width_numeral (Γ := Γ) 15)).eqTrans
    (Foundations.NumeralPrimes.num_mul _ _)
  exact le_trans mono (le_congr val.eqSymm (pw_numeral 2 132).eqSymm numeric)

theorem first_rows (g : FourUnitCharacterName.PeriodCertificate modulus h middle) (small : modulus+1≤16) (y N i j : PTm n) :
    let q : PTm n := num modulus
    let J := reportJT q y
    let H := J+num 8
    let L := reportLT N
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le (height j (S*H)) (unit (num 403))) → (Γ ⊢[PRAAx] minimumAt q J D S H i j) := by
  intro q J H L D S left right row
  have hq : Γ ⊢[PRAAx] le one q := Foundations.NumeralPrimes.num_le g.positive
  have e : Γ ⊢[PRAAx] unit (num 132)*unit (num 403) ≐ unit (num 127)*unit (num 408) :=
    (pw_add two _ _).eqSymm.eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two _ _))
  have budget := le_congr e.eqSymm (.eqRefl _) (SmallCharacterExactWidth.grid_budget q y N hq)
  have band := le_trans (Common.mul_le_mul (width_bound q (Foundations.NumeralPrimes.num_le (a := modulus+1) small)) row) budget
  have pos := PrincipalRightGridFormula.denominator_positive q L H D hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (unit_positive _)
  exact minimum modulus h middle g y N S i j pos (PrincipalRightGridFormula.denominator_le_of_active q L H D i left) right band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitFixedBandReport
