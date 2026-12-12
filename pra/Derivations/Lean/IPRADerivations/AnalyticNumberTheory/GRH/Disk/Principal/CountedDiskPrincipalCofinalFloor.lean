import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.PrincipalEulerCofinalBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRawReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalEulerCofinalTransfer

/-! A literal signed principal vertex at Re(s)≥1+1/R clears the original
report floor for R=2^floor((E−10)/2), with E the report mesh exponent. The
reference Euler observation uses its own cutoff and both of its own
clocks. The number of bits needed by that computation does not enter E. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalCofinalFloor

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (chart_readback coordinate_bound realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalBoundaryGeometry (pole_multiplier_bound)
open CountedDiskPrincipalBoundaryPhase (chart_query_anchor chart_phase_bound)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (precision floorDenominator)
open CountedDiskPrincipalRawReport (nodeFloor)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianRationalMetric (bounded)
open GaussianRationalL1 (rawDen)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRootSchedule (binaryLength)
open GaussianExponentialReference (unit_monotone)
open PrincipalTaylorPrescribedBudget (prescribedStage activeShell majorantBits majorant_caps)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalEulerHeadFloor (denominatorLinear)
open PrincipalEulerCofinalTransfer (scale original_floor)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (E : PTm n) : PTm n := quo (monus E (num 10)) two

def rate (q J L : PTm n) : PTm n := unit (exponent (meshExponent q J L))

private theorem anchor_height (J H : PTm n) (h : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] le (H+num 4) (anchor J) := by
  ipra_le! with [h, QuarticTaylorBudgets.anchor_eq_square J]

theorem rate_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (scale (rate q J L)) (unit (meshExponent q J L)) := by
  let E := meshExponent q J L
  let k := exponent E
  let r := unit k
  let m := majorantBits q J
  have h18 := (majorant_caps q J hq).andE₁
  have h10 : Γ ⊢[PRAAx] le (num 10) E := by ipra_le! with [h18] using [E, m, meshExponent]
  have dbl : Γ ⊢[PRAAx] le (two*k) (monus E (num 10)) := Division.mul_quo_le (.eqRefl two)
  have add : Γ ⊢[PRAAx] le (num 10+(k+k)) E := by ipra_le! with [dbl, eq_add_of_le h10]
  have rPos : Γ ⊢[PRAAx] le one r := by ipra_pos
  have cap : Γ ⊢[PRAAx] le (scale r) (num 1024*(r*r)) := by
    ipra_le! with [rPos] using [scale, denominatorLinear, GaussianDyadicPrefixBounds.capLinear]
  have eq : Γ ⊢[PRAAx] num 1024*(r*r) ≐ unit (num 10+(k+k)) :=
    (congrMul (pw_numeral 2 10).eqSymm (pw_add two k k).eqSymm).eqTrans (pw_add two (num 10) (k+k)).eqSymm
  exact le_trans (le_congr (.eqRefl _) eq cap) (unit_monotone add)

theorem node_floor_of_gap (q J L S H j u R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hr : Γ ⊢[PRAAx] le one R) (paid : Γ ⊢[PRAAx] le (scale R) (unit (meshExponent q J L))) :
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] gap R (realNumerator (anchor J) z) (rawDen z)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro z hg
  let b := rawDen z
  let A := anchor J
  let a := realNumerator A z
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  let E := meshExponent q J L
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let τ := activeShell q J s k
  let N := shortCutoff q τ
  let B := binaryLength q+two*τ
  let P := inputPrecision s N
  let K := samplingClock q J k B P b
  ipra_rcases chart_readback J S H j u hS hH hj hu as ⟨hb, _, zEq'⟩
  have zEq := zEq'.eqSymm
  have height := anchor_height J H hH
  have hT := bounded_radius_mono_one height (chart_phase_bound J S H j u hS hH hj hu)
  have hZ := bound_congr zEq (.eqRefl _) (.eqRefl _) (chart_query_anchor J S H j u hS hH hj hu)
  have hC := bound_congr (qadd_congr (.eqRefl _) zEq) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one (show Γ ⊢[PRAAx] le (H+num 3) A by ipra_le! with [height])
      (pole_multiplier_bound J S H j u hS hj hu))
  have hs := bounded_radius_mono_one height (coordinate_bound J S H j u hS hH hj hu)
  have len := PrincipalEulerCofinalBudget.cutoff_length q J L k s hq
    (by ipra_le! using [s, E, workingPrecision, precision])
  let m := meshPrecisionAtRadius P B A
  let o := observationClockAtRadius P B A (termCountFor q J k)
  have po : Γ ⊢[PRAAx] le P o := le_trans (le_add_right _ _) (le_add_right m _)
  have clockTerm : Γ ⊢[PRAAx] le (o*b) K := le_trans (le_succ_self _) (le_add_right _ _)
  have pk : Γ ⊢[PRAAx] le P K := by ipra_le! with [po, mul_le_mul_left o hb, clockTerm]
  ipra_rcases PrincipalEulerCofinalBudget.payments q J L k (scale R) hq paid as ⟨c1, c2⟩
  have raw := original_floor q J τ K P a b tp tn R A A A A hq hb hr hg hT hZ hC hs
    (show Γ ⊢[PRAAx] le A N by ipra_le! with [len] using [A, N, τ]) len pk c1 c2
  have den : Γ ⊢[PRAAx] le (num 4*(R*denominatorLinear R)) (floorDenominator q J L) := by
    ipra_le! with [paid, unit_monotone (le_succ_self E)] using [E, scale, floorDenominator]
  refine lower_weaken _ one _ _ _ (by ipra_pos) ?_ ?_ raw
  · ipra_pos using [denominatorLinear, GaussianDyadicPrefixBounds.capLinear]
  · ipra_le! with [den]

theorem strip (q J L S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let z := chartPoint (vertexCenter J S H j) u
    let R := rate q J L
    (Γ ⊢[PRAAx] le (succ R*rawDen z) (R*realNumerator (anchor J) z)) → (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro z R hm
  have hr : Γ ⊢[PRAAx] le one R := by ipra_pos
  have hab := mul_le_cancel_at (Common.pos_of_one_le hr)
    (show Γ ⊢[PRAAx] le (R*rawDen z) (R*realNumerator (anchor J) z) by ipra_le! with [hm])
  exact node_floor_of_gap q J L S H j u R hq hS hH hj hu hr (rate_paid q J L hq) (.andI hab hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalCofinalFloor
