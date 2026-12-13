import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionProjector

/-! Clear the primitive-sample comparison at the denominator of its exact trace difference. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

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

open TerminalVacuumRamanujanPolynomial (tracePolynomial subst_tracePolynomial subst_polynomial)
open TerminalVacuumRamanujanPolynomialEvaluation (scaledPolynomial subst_scaledPolynomial
  evaluations_at observationClock cost)
open CharacterRootSeparation (separationPrecision)
open GaussianRationalPowerDifference (bounded_power_integer)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap subst_coefficientCap)
open TerminalVacuumCyclotomicPrimitiveLabels (below)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open TerminalVacuumRamanujanSchedule (phase)

open GaussianRationalFiniteSum (sum_canonical)

def overhead (P N C : PTm n) := phi P*(succ N*coefficientCap C)+(succ N*coefficientCap C)
def query (P N t : PTm n) := TerminalVacuumCyclotomicPowers.clock N t + phase P t

theorem compare_side (P N C p t : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (len : Γ ⊢[PRAAx] length C ≐ succ N) (h : Γ ⊢[PRAAx] le (query P N t) p) :
    Γ ⊢[PRAAx] distanceBounded (sampled C p P) (exactTrace C N P) (overhead P N C) (unit t) :=
  TerminalVacuumCyclotomicHornerTrace.sampled_trace C N p P (coefficientCap C) t len hp
    (le_trans (le_add_right _ _) h) (le_trans (le_add_left _ _) h)
    (TerminalVacuumCyclotomicComputedProduct.coefficient_rows C N _ len (le_refl _))

private theorem pad_size (C N b : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] length (pad C b) ≐ succ (N+b) :=
  (pad_length _ _).eqTrans ((congrAdd h (.eqRefl b)).eqTrans (succ_add _ _))

theorem exact_pair (f : PTm 2) (P x b : PTm n) (hp : Γ ⊢[PRAAx] le two P) :
    Γ ⊢[PRAAx] exactTrace (image f P x b) (pred P+b) P ≐
      exactTrace (scaled f P x b) (pred P+b) P := by
  let A := image f P x b
  let B := scaled f P x b
  let N := pred P+b
  let C := overhead P N A+(phi P*priceAt f P x b+overhead P N B)
  let D := GaussianRationalMetric.qsub (exactTrace A N P) (exactTrace B N P)
  let r := GaussianRationalSlackRemoval.precision D zero one C
  let t := r+separationPrecision P
  let p := query P N t+observationClock P (pred P) t
  have h : Γ ⊢[PRAAx] le (query P N t) p := le_add_right _ _
  have h1 := le_trans (le_succ_self one) hp
  have l := compare_side P N A p t h1 (pad_size _ _ _
    (TerminalVacuumRamanujanPolynomial.polynomial_length _ _ _)) h
  have right := compare_side P N B p t h1 (pad_size _ _ _
    (TerminalVacuumRamanujanPolynomialEvaluation.scaled_length _ _ _ _)) h
  have m := transfer_sum f P x b p t hp (le_add_left _ _) (le_add_left _ _)
  have u := unit_positive (Γ:=Γ) t
  have near := distance_triangle_same _ _ _ _ _ _ u (distance_symmetric _ _ _ _ u l)
    (distance_triangle_same _ _ _ _ _ _ u m right)
  have e : Γ ⊢[PRAAx] le (unit r) (unit t) :=
    le_congr (Common.mul_one_right _) (pw_add two r (separationPrecision P)).eqSymm
      (mul_le_mul_left _ (unit_positive _))
  exact remove (sum_canonical _ _ _) (sum_canonical _ _ _)
    (distance_radius_mono _ _ _ _ _ _ u (unit_positive r) (mul_le_mul_left C e) near)

#print axioms exact_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
