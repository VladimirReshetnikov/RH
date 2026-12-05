import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUnityRealBand
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAllModuliMargin

/-! The original signed comparator is positive throughout a finite
vertical neighborhood of [1/2,1) for every positive modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAllModuliRealBand

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (against_source precision eligible_node_comparison raw_floor_from_source rawSample)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den norm_from_distance_same distance_symmetric)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qadd_canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (innerNumerator valueCap scheduled_distance)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap centered_vertex_three_eighths_gap)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawDenominator (q : PTm n) := num 4*q*q*q
def marginDenominator (q : PTm n) := num 16*q*q*q
def widthDenominator (q J : PTm n) := marginDenominator q*succ (valueCap q J)

private theorem raw_positive (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (rawDenominator q) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 3)) hq) hq) hq

private theorem eight_le_margin (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 8) (marginDenominator q) := by
  have cube := Common.mul_le_mul (Common.mul_le_mul hq hq) hq
  have x := mul_le_mul_left (num 16) cube
  exact le_trans (le_of_eq_add (d := num 8) (by ipra_ring))
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] num 16*(one*one*one) ≐ num 16)
      (by unfold marginDenominator; ipra_ring) x)

/-- The original report separation has at least twice the transfer
denominator, uniformly in the modulus and cutoff. -/
theorem reserve (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (two*marginDenominator q) (unit (meshExponent q J L+two)) := by
  let v := majorantBits q J
  let n := GaussianRootSchedule.binaryLength (num 128*L)
  have caps := majorant_caps q J hq
  have cap : Γ ⊢[PRAAx] le q (unit v) := le_trans (le_succ_self q) caps.andE₂.andE₂
  have e3 : Γ ⊢[PRAAx] pw q (num 3) ≐ q*q*q := (pw_succ q two).eqTrans (congrMul (Common.pw_two q) (.eqRefl _))
  have lhs : Γ ⊢[PRAAx] two*marginDenominator q ≐ num 32*pw q (num 3) :=
    (by unfold marginDenominator; ipra_ring : Γ ⊢[PRAAx] two*marginDenominator q ≐ num 32*(q*q*q)).eqTrans
      (congrMul (.eqRefl _) e3.eqSymm)
  have exp : Γ ⊢[PRAAx] le (num 5+v*num 3) (meshExponent q J L+two) := by
    change Γ ⊢[PRAAx] le (num 5+v*num 3) (v*(num 13+num 11*(n+num 5))+two)
    ipra_le sl caps.andE₁+64*sl (zero_le v)+11*sl (zero_le (v*n))+sl (zero_le (num 15))
  have r : Γ ⊢[PRAAx] num 32*pw (unit v) (num 3) ≐ unit (num 5+v*num 3) :=
    (congrMul (pw_numeral 2 5).eqSymm (pw_pow two v (num 3))).eqTrans (pw_add two _ _).eqSymm
  exact le_trans (le_congr lhs.eqSymm r (mul_le_mul_left (num 32) (pw_le_pw (num 3) cap))) (unit_monotone exp)

/-- Every original signed chart sample in the projected critical
interval and within 1/[16q³(1+valueCap(q,J))] of the real axis clears
the original raw floor. -/
theorem node_floor (q J L S H i j u : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] le (widthDenominator q J*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a meshNear left right band
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) left)) (.eqRefl (two*a)))
  have start := PrincipalRealAllModuliMargin.scheduled_lower q J L a b zero (b*zero) hq ha right left (mul_zero b).eqSymm
  exact CountedDiskPrincipalUnityRealBand.node_with_budget q J L S H i j u (rawDenominator q) (marginDenominator q)
    hq hL hS hH hl hr hj hu (raw_positive q hq) (eight_le_margin q hq)
    (le_of_eq_add (d := zero) (by unfold rawDenominator marginDenominator; ipra_ring)) (reserve q J L hq)
    meshNear left right band start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAllModuliRealBand
