import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionFactor

/-! Compare the trace-polynomial transform and scalar multiplication by the
period after any common monomial shift. The primitive label set is nonzero
when the period exceeds one. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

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

variable (f : PTm 2)

def image (P x b : PTm n) := pad (tracePolynomial f P (succ (pred P)) x) b
def scaled (P x b : PTm n) := pad (scaledPolynomial f P (pred P) x) b
def priceAt (P x b : PTm n) := pw cap b * cost f P (pred P) x

ipra_subst image [subst_pad,subst_tracePolynomial]
ipra_subst scaled [subst_pad,subst_scaledPolynomial]
ipra_subst observationClock [TerminalVacuumRamanujanProjector.clock,TerminalVacuumRamanujanSchedule.subst_phase,
  CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,TerminalVacuumCyclotomicPowers.subst_clock]
ipra_subst priceAt [cost,TerminalVacuumRamanujanPolynomialEvaluation.sourceCost,
  TerminalVacuumRamanujanPolynomialEvaluation.traceCost,subst_coefficientCap,subst_polynomial,
  subst_tracePolynomial,TerminalVacuumRamanujanProjector.error,TerminalVacuumRamanujanModeMatrix.subst_pairBudget,
  TerminalVacuumRamanujanModeCollapse.subst_rowBudget,cap,pw,PTm.subst_num]

private theorem nonzero (P a : PTm n) (hp : Γ ⊢[PRAAx] le two P) (cop : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) := by
  ipra_rcases zero_or_succ a as h | h with [hp,cop]
  · have pos := Common.pos_of_one_le (le_trans (le_succ_self one) hp)
    have hd := dvd_congr h.eqSymm (dvd_congr_left pos.eqSymm (dvd_zero (pred P)))
    have e := eq_one_of_coprime_dvd pos cop hd
    exact .botE _ ((Common.ne_of_lt (show (a ≐ zero) :: Γ ⊢[PRAAx] lt one P from hp)).impE e.eqSymm)
  · exact h

theorem transfer_node (P x b p r t : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (hr : Γ ⊢[PRAAx] lt r (phi P))
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) t)
    (late : Γ ⊢[PRAAx] le (observationClock P (pred P) t) p) :
    Γ ⊢[PRAAx] distanceBounded (hornerTerm (image f P x b) p P r)
      (hornerTerm (scaled f P x b) p P r) (priceAt f P x b) (unit t) := by
  let a := label P r
  let A := pred a
  let z := generator p P (succ A)
  let y := entry (nodes p P) r
  have h := le_trans (le_succ_self one) hp
  have u := unit_label P r h hr
  have e := nonzero P a hp u
  have ha := lt_of_lt_of_le (lt_congr (.eqRefl A) e.eqSymm (Order.lt_succ_of_le (le_refl A)))
    (le_of_lt (below P r hr))
  have cop := (DiophantineNumberTheory.GcdNormalize.congrGcd e.eqSymm (.eqRefl P)).eqTrans
    (gcd_comm_one e u)
  have node : Γ ⊢[PRAAx] y ≐ z := by
    refine (generator_at p P r h hr).eqTrans ?_
    ipra_congr (generator (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl P,e]
      using [TerminalVacuumCyclotomicPowers.subst_generator]
  have read (C : PTm n) : Γ ⊢[PRAAx] evaluate (pad C b) y ≐ qmul (power z b) (evaluate C z) :=
    (GaussianPolynomialMonicCompanion.evaluation_congr (.eqRefl _) node).eqTrans
      ((evaluate_pad _ _ _).eqTrans (qmul_commutative _ _))
  exact distance_congr (read _).eqSymm (read _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive _) (bounded_power_integer z cap b (generator_bound _ _ _ h))
      (evaluations_at f P (pred P) x p A t h ha cop sep late))

theorem transfer_sum (P x b p t : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (sep : Γ ⊢[PRAAx] le (separationPrecision P) t)
    (late : Γ ⊢[PRAAx] le (observationClock P (pred P) t) p) :
    Γ ⊢[PRAAx] distanceBounded (sampled (image f P x b) p P)
      (sampled (scaled f P x b) p P) (phi P*priceAt f P x b) (unit t) := by
  ipra_qsum_dist (priceAt f P x b) (unit t) [hi] with [hp,sep,late] using
    [sampled,subst_unit,subst_priceAt,subst_image,subst_scaled,subst_observationClock,
      TwistThetaGaussParseval.subst_separation_precision,phi]
  ipra_scope i sh Δ shifting [P,x,b,p,t]
  exact distance_congr (horner_at _ _ _ _).eqSymm (horner_at _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (transfer_node f P' x' b' p' i t' hp hi sep late)

#print axioms transfer_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
