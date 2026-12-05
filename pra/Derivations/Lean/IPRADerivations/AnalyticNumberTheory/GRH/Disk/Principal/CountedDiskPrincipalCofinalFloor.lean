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
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalHorner (positive_product)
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
open PrincipalEulerCofinalReference (denominator_positive)
open PrincipalEulerCofinalTransfer (scale original_floor)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterRealWeightAgreement (comparisonBit)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RawCharacterDyadicRate (gap)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (E : PTm n) : PTm n := quo (monus E (num 10)) two

def rate (q J L : PTm n) : PTm n := unit (exponent (meshExponent q J L))

private theorem anchor_height (J H : PTm n) (h : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] le (H+num 4) (anchor J) := by
  let x := J+num 12
  have hx : Γ ⊢[PRAAx] le one x := le_trans (Common.one_le_succ _) (le_add_left (num 12) J)
  have hh : Γ ⊢[PRAAx] le (H+num 4) x := by dsimp [x]; ipra_le sl h
  have sq := le_congr (one_mul x) (.eqRefl _) (mul_le_mul_right x hx)
  have scaled := mul_le_mul_right (x*x) (Common.one_le_succ (Γ := Γ) (num 1023))
  exact le_trans hh (le_trans sq (le_congr (one_mul _) (QuarticTaylorBudgets.anchor_eq_square J).eqSymm scaled))

theorem rate_paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (scale (rate q J L)) (unit (meshExponent q J L)) := by
  let E := meshExponent q J L
  let k := exponent E
  let r := unit k
  let m := majorantBits q J
  let g := binaryLength (num 128*L)
  have h18 := (majorant_caps q J hq).andE₁
  have mE : Γ ⊢[PRAAx] le m E := by
    change Γ ⊢[PRAAx] le m (m*(num 13+num 11*(g+num 5)))
    ipra_le 67*sl (zero_le m)+11*sl (zero_le (m*g))
  have h10 : Γ ⊢[PRAAx] le (num 10) E := le_trans (le_of_eq_add (d := num 8) (by ipra_ring)) (le_trans h18 mE)
  have dbl : Γ ⊢[PRAAx] le (two*k) (monus E (num 10)) := Division.mul_quo_le (.eqRefl two)
  have add : Γ ⊢[PRAAx] le (num 10+(k+k)) E := le_congr (by ipra_ring) (eq_add_of_le h10).eqSymm (add_le_add_left (num 10) dbl)
  have r2 : Γ ⊢[PRAAx] le r (r*r) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right r (unit_positive k))
  have cap : Γ ⊢[PRAAx] le (scale r) (num 1024*(r*r)) := by
    unfold scale denominatorLinear GaussianDyadicPrefixBounds.capLinear
    ipra_le 256*sl r2+256*sl (zero_le (r*r))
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
  have read := chart_readback J S H j u hS hH hj hu
  have hb : Γ ⊢[PRAAx] le one b := read.andE₁
  have zEq : Γ ⊢[PRAAx] z ≐ centeredQuery J a b tp tn b := read.andE₂.andE₂.eqSymm
  have height := anchor_height J H hH
  have h3 : Γ ⊢[PRAAx] le (H+num 3) A := le_trans (le_of_eq_add (d := one) (by ipra_ring)) height
  have hT := bounded_radius_mono_one height (chart_phase_bound J S H j u hS hH hj hu)
  have hZ := bound_congr zEq (.eqRefl _) (.eqRefl _) (chart_query_anchor J S H j u hS hH hj hu)
  have hC := bound_congr (qadd_congr (.eqRefl _) zEq) (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one h3 (pole_multiplier_bound J S H j u hS hj hu))
  have hs := bounded_radius_mono_one height (coordinate_bound J S H j u hS hH hj hu)
  have es : Γ ⊢[PRAAx] le E s := le_trans (le_succ_self E) (le_trans (le_add_right _ _) (le_add_right _ _))
  have len := PrincipalEulerCofinalBudget.cutoff_length q J L k s hq es
  have span : Γ ⊢[PRAAx] le A N := le_trans (by ipra_le 9*sl (zero_le A)) len
  let m := meshPrecisionAtRadius P B A
  let o := observationClockAtRadius P B A (termCountFor q J k)
  have po : Γ ⊢[PRAAx] le P o := le_trans (le_add_right _ _) (le_add_right m _)
  have ob : Γ ⊢[PRAAx] le o (o*b) := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left o hb)
  have pk : Γ ⊢[PRAAx] le P K := le_trans po (le_trans ob (le_trans (le_succ_self _) (le_add_right (comparisonBit o b) _)))
  have costs := PrincipalEulerCofinalBudget.payments q J L k (scale R) hq paid
  have raw := original_floor q J τ K P a b tp tn R A A A A hq hb hr hg hT hZ hC hs span len pk costs.andE₁ costs.andE₂
  let g := R*denominatorLinear R
  have pos := positive_product _ _ hr (denominator_positive R)
  have den : Γ ⊢[PRAAx] le (num 4*g) (floorDenominator q J L) := le_trans
    (by change Γ ⊢[PRAAx] le (num 4*g) (num 8*g); ipra_le 4*sl (zero_le g))
    (le_trans paid (unit_monotone (le_succ_self E)))
  exact lower_weaken _ one _ _ _ (unit_positive _) (positive_product _ _ (Common.one_le_succ _) pos)
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm den) raw

theorem strip (q J L S H j u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let z := chartPoint (vertexCenter J S H j) u
    let R := rate q J L
    (Γ ⊢[PRAAx] le (succ R*rawDen z) (R*realNumerator (anchor J) z)) → (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro z R hm
  have hr : Γ ⊢[PRAAx] le one R := unit_positive _
  have hab := mul_le_cancel_at (Common.pos_of_one_le hr) (le_trans (mul_le_mul_right (rawDen z) (le_succ_self R)) hm)
  exact node_floor_of_gap q J L S H j u R hq hS hH hj hu hr (rate_paid q J L hq) (.andI hab hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalCofinalFloor
