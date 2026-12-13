import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionMoment

/-! A single unit impulse in the full periodic projection gives the actual Ramanujan column. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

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

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open SpreadNeighborCyclotomic (traceProduct subst_traceProduct signed_difference unit_parts
  read_scan translated_product exchanged_product basis_entry powerBasis form subst_powerBasis subst_form)
open TerminalVacuumCyclotomicHornerTrace (arithmetic subst_arithmetic exactTrace)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumZetaCoordinate (numerator exponent exponent_read)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)

open SpreadNeighborCyclotomic (factorScan factorCount subst_factorScan subst_factorCount)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData)
open GaussianRationalFiniteSum (sum_congr_bounded)

open TerminalVacuumRamanujanPolynomial (tracePolynomial subst_tracePolynomial polynomial_length coefficient_at trace_at)
open TerminalVacuumRamanujanPolynomialEvaluation (scaledPolynomial subst_scaledPolynomial scaled_length)
open TerminalVacuumCyclotomicShiftedTrace (trace_shift)
open GaussianRationalRightPadding (pad)

open GaussianRationalMatrixFiniteSums (deltaSum sum_delta_canonical)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open TerminalVacuumZetaCoordinate (exactBody data subst_data)

def spike : PTm 2 := delta (var 1) (var 0)
def run : PTm 2 := TerminalVacuumZetaCoordinate.arithmetic (fstT (var 1)) (sndT (var 1)) (var 0)

theorem run_at (q k i : PTm n) :
    Γ ⊢[PRAAx] inst2 run i (pairT q k) ≐ TerminalVacuumZetaCoordinate.arithmetic q k i := by
  ipra_eval [run,TerminalVacuumZetaCoordinate.subst_arithmetic]

theorem spike_at (q k i r : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody spike) r (data q k i) ≐
      qmul (delta i r) (TerminalVacuumZetaCoordinate.arithmetic q k r) := by
  ipra_eval [exactBody,data,spike,GaussianRationalFiberVandermonde.subst_delta,
    TerminalVacuumZetaCoordinate.subst_arithmetic]

theorem impulse (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] lt k q) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] numerator spike q k q i ≐ traceProduct q k i := by
  have e := run_at (Γ := Γ) q k i
  have c := GaussianRationalHorner.canonical_congr e (GaussianRationalMetric.qsub_canonical _ _)
  refine Prf.eqTrans ?_ ((sum_delta_canonical run q i (pairT q k) hi c).eqTrans
    (e.eqTrans (arithmetic_at i hq (le_of_lt hk))))
  unfold numerator deltaSum
  ipra_qsum_congr [_hr] using [subst_data]
  exact (spike_at _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (run_at _ _ _).eqSymm)

#print axioms impulse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
