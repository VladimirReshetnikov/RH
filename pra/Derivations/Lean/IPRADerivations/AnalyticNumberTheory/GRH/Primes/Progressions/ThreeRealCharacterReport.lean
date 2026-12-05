import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.ThreeRealCharacterName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalUniformCollar

/-! The original retained logarithm observation passes at every
real-axis vertex for modulus three throughout 1/2 ≤ Re(s) ≤ 4. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterReport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRootSchedule (binaryLength)
open RetainedAxisReportCollar (axisSelected)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open RetainedReportVertexMinimum (minimumAt)
open GeneratedVertexNormSamples (values_succ)
open PrincipalTaylorPrescribedBudget (prescribedStage)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minimum (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S)) :
    let q : PTm n := num 3
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] j ≐ S*H) → (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro q J H real
  let L := reportLT N
  let D := resolutionT q L H
  let E := precisionExponentT q L H
  let o := axisSelected q J L S i j
  let k := prescribedStage q J L
  let z := QuadraticRightBoxGrid.centeredVertex J S H i j
  have hq : Γ ⊢[PRAAx] le one q := Common.one_le_succ two
  have enough := RetainedAxisReportPrecision.precision_pays_with_slack q y N (num 8) hq
    (le_of_eq_add (d := num 142) (by ipra_ring))
  have stage : Γ ⊢[PRAAx] le (num 8+num 539) E := le_trans
    (le_of_eq_add (d := binaryLength (num 8*(two*RetainedNonrealAxisCenter.shift q J J))) (by ipra_ring)) enough
  have radius : Γ ⊢[PRAAx] le (num 8*num 16 : PTm n) (unit (num 8)) :=
    le_congr (.eqRefl _) (pw_numeral 2 8).eqSymm (le_of_eq_add (d := num 128) (by ipra_ring))
  have paid := (RetainedReportRateFloor.counted_budget q J L (num 8) (num 16) radius stage).andE₁
  apply RetainedReportRateFloor.minimum_of_selected_floor q J L S i j (num 8) (num 16) (Common.one_le_succ (num 15)) radius stage
  refine .impI ?_
  let Δ := lt zero (GeneratedExponentTables.count q) :: Γ
  have live : Δ ⊢[PRAAx] lt o (GeneratedExponentTables.count q) :=
    Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have core := ThreeRealCharacterName.stored_lower o J S H i j k live hS.wk half.wk hr.wk real.wk (le_refl _) paid.wk
  exact lower_congr (values_succ q J k z o live).eqSymm (.eqRefl _) (by ipra_ring) core

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterReport
