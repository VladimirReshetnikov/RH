import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionEstimate

/-! Shift the reduced polynomial by any nonnegative exponent. On each primitive node
it agrees with the corresponding single monomial to a common explicit precision. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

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

def shifted (P j b : PTm n) := pad (powers P j) b
def penalty (P j b : PTm n) := pw cap b * loss P j + one
def precision (P j b t : PTm n) :=
  clock P t + TerminalVacuumCyclotomicPowers.clock (j+b) t

ipra_subst shifted [subst_pad,subst_powers]
ipra_subst penalty [pw,cap,PTm.subst_num,subst_loss]
ipra_subst precision [TerminalVacuumCyclotomicNativeResidual.subst_clock,
  TerminalVacuumCyclotomicPowers.subst_clock]

theorem compare (k j b p a t : PTm n) (cop : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (late : Γ ⊢[PRAAx] le (precision (succ k) j b t) p) :
    let P := succ k
    let z := generator p P a
    Γ ⊢[PRAAx] distanceBounded (evaluate (shifted P j b) z)
      (CharacterRootObservation.rootSample p P (rem ((j+b)*a) P)) (penalty P j b) (unit t) := by
  intro P z
  have hp := Common.one_le_succ (Γ := Γ) k
  have h := unit_positive (Γ := Γ) t
  have factor := GaussianRationalPowerDifference.bounded_power_integer z cap b (generator_bound p P a hp)
  have e := at_generator k j p a t cop (le_trans (le_add_right _ _) late)
  have d := distance_mul_left_one h factor (distance_symmetric _ _ _ _ h e)
  have u := distance_congr
    ((qmul_commutative _ _).eqTrans (evaluate_pad (powers P j) z b).eqSymm)
    ((qmul_commutative _ _).eqTrans (power_add z j b).eqSymm) (.eqRefl _) (.eqRefl _) d
  have v := uniform_at p P a (j+b) (j+b) t hp (le_refl _) (le_trans (le_add_left _ _) late)
  have swap : Γ ⊢[PRAAx] CharacterRootObservation.rootSample p P (rem (a*(j+b)) P) ≐
      CharacterRootObservation.rootSample p P (rem ((j+b)*a) P) := by
    ipra_congr (CharacterRootObservation.rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,congrAp2 remF (mul_comm _ _) (.eqRefl P)]
      using [CharacterRootObservation.subst_rootSample]
  exact distance_triangle_same _ _ _ _ _ _ h u
    (distance_congr (.eqRefl _) swap (.eqRefl _) (.eqRefl _) v)

theorem at_node (k j b p t r : PTm n) (hr : Γ ⊢[PRAAx] lt r (phi (succ k)))
    (late : Γ ⊢[PRAAx] le (precision (succ k) j b t) p) :
    let P := succ k
    Γ ⊢[PRAAx] distanceBounded (hornerTerm (shifted P j b) p P r)
      (compactTerm p P (j+b) r) (penalty P j b) (unit t) := by
  intro P
  have h := Common.one_le_succ (Γ := Γ) k
  have g := GaussianPolynomialMonicCompanion.evaluation_congr (.eqRefl (shifted P j b))
    (generator_at p P r h hr)
  exact distance_congr g.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (compare k j b p _ t (unit_label P r h hr) late)

theorem summed (k j b p t : PTm n) (late : Γ ⊢[PRAAx] le (precision (succ k) j b t) p) :
    let P := succ k
    Γ ⊢[PRAAx] distanceBounded (sampled (shifted P j b) p P)
      (powerTrace p P (j+b)) (phi P*penalty P j b) (unit t) := by
  intro P
  ipra_qsum_dist (penalty P j b) (unit t) [hi] with [late] using
    [P,sampled,powerTrace,subst_unit,subst_shifted,subst_penalty,subst_precision,subst_data,phi]
  ipra_scope i sh Δ shifting [k,j,b,p,t]
  let Q := succ k'
  exact distance_congr (horner_at (shifted Q j' b') p' Q i).eqSymm
    (compact_at p' Q (j'+b') i).eqSymm (.eqRefl _) (.eqRefl _) (at_node k' j' b' p' t' i hi late)

#print axioms summed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
