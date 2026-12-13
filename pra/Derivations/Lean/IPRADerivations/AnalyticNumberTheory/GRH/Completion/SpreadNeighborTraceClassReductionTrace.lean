import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionNodes

/-! Eliminate the numerical phase error by the rational code separation theorem.
The result is an exact Ramanujan trace identity for every shifted column. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate)
open GaussianPolynomialMonicCompanion (rowShape values values_length monicValues)
open GaussianMonicCyclicBasis (orbit subst_orbit orbit_basis orbit_zero orbit_succ basis)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_pred)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianBalancedRadiusSyntax (coefficient)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree subst_cyclotomicRow)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open GaussianMonicCyclicBasis (unitRows unit_shape subst_unitRows)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalMonicReduction (constant constant_length constant_evaluation subst_constant
  singleton_lookup singleton_length)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPolynomialBuffers (pad_leading pad_tail)
open GaussianPolynomialMonicCompanion (subst_values)
open GaussianRationalHorner (hornerF subst_evaluate)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same
  distance_symmetric)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (power bound_congr)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianPolynomialMultiplicationResidualBound (leadingRows approximate_stage_evaluation)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open TerminalVacuumCyclotomicPowers (generator cap)
open TerminalVacuumCyclotomicResidualClock (clock)

open TerminalVacuumCyclotomicPrimitiveLabels (label unit_label)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes generator_at)
open TerminalVacuumCyclotomicHornerTrace (sampled hornerTerm horner_at exactTrace arithmetic)
open TerminalVacuumCyclotomicCompactTrace (powerTrace compactTerm compact_at power_trace_eq)
open TerminalVacuumRamanujanMobius (subst_data)
open TerminalVacuumCyclotomicPowers (uniform_at)
open GaussianRationalRightPadding (pad pad_length evaluate_pad subst_pad)
open GaussianRationalPowerAlgebra (qmul_commutative power_add)
open GaussianRationalRoundedPower (distance_mul_left_one)

open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSlackRemoval (slack slack_removal_at)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap)
open TerminalVacuumRamanujanSchedule (phase)
open SpreadNeighborCyclotomic (traceProduct sampled_power signed_difference unit_parts)

def degree (P b : PTm n) := pred (phi P) + b

def price (P j b : PTm n) :=
  let M := succ (degree P b)*coefficientCap (shifted P j b)
  (phi P*M + M) + (phi P*penalty P j b + one)

def phaseClock (P j b t : PTm n) :=
  (TerminalVacuumCyclotomicPowers.clock (degree P b) t + phase P t) + precision P j b t

def actual (P j b : PTm n) := exactTrace (shifted P j b) (degree P b) P

theorem shifted_size (P j b : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] length (shifted P j b) ≐ succ (degree P b) :=
  (pad_length _ _).eqTrans
    ((congrAdd ((size _ _).eqTrans (Common.pos_of_one_le (totient_positive _ hp))) (.eqRefl b)).eqTrans
      (succ_add _ _))

theorem approximation (k j b p t : PTm n)
    (late : Γ ⊢[PRAAx] le (phaseClock (succ k) j b t) p) :
    let P := succ k
    Γ ⊢[PRAAx] distanceBounded (actual P j b) (arithmetic P (j+b)) (price P j b) (unit t) := by
  intro P
  let N := degree P b
  let C := shifted P j b
  let A := coefficientCap C
  have hP := Common.one_le_succ (Γ := Γ) k
  have u := unit_positive (Γ := Γ) t
  have left : Γ ⊢[PRAAx] le (TerminalVacuumCyclotomicPowers.clock N t + phase P t) p :=
    le_trans (le_add_right _ _) late
  have clock₀ := le_trans (le_add_left _ _) left
  have len := shifted_size P j b hP
  have caps := TerminalVacuumCyclotomicComputedProduct.coefficient_rows C N A len (le_refl _)
  have exactSide := TerminalVacuumCyclotomicHornerTrace.sampled_trace C N p P A t len hP
    (le_trans (le_add_right _ _) left) clock₀ caps
  have obs := summed k j b p t (le_trans (le_add_left _ _) late)
  have raw := TerminalVacuumRamanujanTrace.observed_at p P (j+b) t hP clock₀
  have right := distance_congr (power_trace_eq _ _ _ hP).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) raw
  exact distance_triangle_same _ _ _ _ _ _ u (distance_symmetric _ _ _ _ u exactSide)
    (distance_triangle_same _ _ _ _ _ _ u obs right)

theorem remove {x y c : PTm n} (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y)
    (near : Γ ⊢[PRAAx] distanceBounded x y c
      (unit (GaussianRationalSlackRemoval.precision (qsub x y) zero one c))) :
    Γ ⊢[PRAAx] x ≐ y := by
  let D := qsub x y
  let t := GaussianRationalSlackRemoval.precision D zero one c
  have guard : Γ ⊢[PRAAx] slack D zero one c t :=
    bound_congr (.eqRefl _) (by ipra_ring)
      (show Γ ⊢[PRAAx] pw two t ≐ one*pw two t from (one_mul _).eqSymm) near
  have vanish := slack_removal_at D zero one c (le_refl _) guard
  have norm := GaussianRationalMetric.bounded_zero_norm D (GaussianRationalL1.rawGaussian D)
    (GaussianRationalL1.rawDen D) one (GaussianRationalL1.raw_den_positive D) (le_refl _)
    (GaussianRationalL1.raw_represents D) vanish
  have diff := GaussianRationalFiniteRoots.canonical_zero_of_norm_zero D (qsub_canonical x y) norm
  have same := (GaussianRationalValueEquality.recode_eq_iff_difference_zero x y).iffMpr diff
  exact (recode_eq x hx).eqSymm.eqTrans (same.eqTrans (recode_eq y hy))

theorem exact_shift (k j b : PTm n) :
    let P := succ k
    Γ ⊢[PRAAx] actual P j b ≐ arithmetic P (j+b) := by
  intro P
  let D := qsub (actual P j b) (arithmetic P (j+b))
  let t := GaussianRationalSlackRemoval.precision D zero one (price P j b)
  exact remove (sum_canonical _ _ _) (qsub_canonical _ _)
    (approximation k j b (phaseClock P j b t) t (le_refl _))

#print axioms exact_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
