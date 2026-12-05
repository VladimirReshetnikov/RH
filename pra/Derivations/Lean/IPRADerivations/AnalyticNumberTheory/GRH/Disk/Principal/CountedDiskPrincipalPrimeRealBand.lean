import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUnityRealBand
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealPrimePowerMargin

/-! A positive-width strip on the critical real interval for the
principal signed sample at every prime-power modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPrimeRealBand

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

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CountedDiskPrincipalUnityRealBand (widthAt node_floor_of_raw)

/-- The original signed mesh raw test at every prime modulus, throughout
1/2≤Re(s)<1 and |Im(s)|≤1/[128(1+valueCap(q,J))]. -/
theorem node_floor (q J L S H i j u : PTm n) (hp : Γ ⊢[PRAAx] prime q) (hL : Γ ⊢[PRAAx] le (num 8) L)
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
    (Γ ⊢[PRAAx] le (widthAt q J*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a meshNear left right band
  have hq := le_trans Common.one_le_two hp.andE₁
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) left)) (.eqRefl (two*a)))
  have ref := PrincipalRealPrimeMargin.scheduled_lower q J L a b zero (b*zero) hp ha right left (mul_zero b).eqSymm
  have start := lower_weaken _ one (num 32) one (num 16) (Common.one_le_succ _) (Common.one_le_succ _)
    (le_of_eq_add (d := num 16) (by ipra_ring)) ref
  exact node_floor_of_raw q J L S H i j u hq hL hS hH hl hr hj hu meshNear left right band start

/-- The original signed mesh raw test at all prime powers, throughout
1/2≤Re(s)<1 and |Im(s)|≤1/[128(1+valueCap(q,J))]. -/
theorem prime_power_node_floor (d e J L S H i j u : PTm n) (hp : Γ ⊢[PRAAx] prime d) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let q := pw d (succ e)
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] le (widthAt q J*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro q M B z b a meshNear left right band
  have hd := le_trans Common.one_le_two hp.andE₁
  have hq := pw_one_le hd (succ e)
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) left)) (.eqRefl (two*a)))
  have ref := PrincipalRealPrimePowerMargin.scheduled_lower d e J L a b zero (b*zero) hp ha right left (mul_zero b).eqSymm
  have start := lower_weaken _ one (num 32) one (num 16) (Common.one_le_succ _) (Common.one_le_succ _)
    (le_of_eq_add (d := num 16) (by ipra_ring)) ref
  exact node_floor_of_raw q J L S H i j u hq hL hS hH hl hr hj hu meshNear left right band start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalPrimeRealBand
