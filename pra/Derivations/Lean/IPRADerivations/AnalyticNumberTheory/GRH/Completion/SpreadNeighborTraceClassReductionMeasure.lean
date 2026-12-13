import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionContraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReferenceGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDeterminantDivisor

/-! Compute both integer determinants in the weak inverse identity. The sign of the cyclotomic determinant comes from the integral Gram presentation. -/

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

open GaussianScalarDeterminant (scalarDet scalar_det_canonical subst_scalarDet)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive_congr)
open SourceCoefficientReductionSignedScalar (signed signed_zero)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborIntegralProduct (multiply total)
open SpreadNeighborScalar (plus minus)
open SpreadNeighborTraceFamily.Family (discriminantOf integral_det)
open SpreadNeighborCyclotomic (basis_metric)

def metric (q : PTm n) := rightMap (reduction q) (dual q) (phi q) q (phi q)
def disc (q : PTm n) := discriminantOf (core q) (phi q)
def auxiliary (q : PTm n) := scalarDet (metric q) (phi q)

ipra_subst metric [subst_rightMap,subst_reduction,subst_dual,phi]
ipra_subst disc [SpreadNeighborTraceFamily.Family.subst_discriminantOf,subst_core,phi]
ipra_subst auxiliary [subst_metric,subst_scalarDet,phi]

theorem metric_integral (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] SpreadNeighborIntegral.integral (metric q) (phi q) := by
  ipra_enter [hi,hj] with [hq] using [subst_integer,subst_metric,subst_cell,phi]
  unfold metric
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hj] using [subst_integer]
  apply total
  ipra_enter [hk] with [hq,hi,hj] using [subst_integer,subst_scalarData,subst_reduction,subst_dual,phi]
  ipra_rw [scalar_body_at] using [subst_integer]
  exact multiply (matrix_integer hq hi hk)
    (transport (transpose_lookup _ _ _ _ _ hk hj) (matrix_integer hq hj hk))

theorem measured (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarDet (core q) (phi q) ≐ signed (disc q) zero := by
  have h := basis_metric hq
  exact integral_det h.andE₁
    (positive_congr (SpreadNeighborDeterminantPull.congr h.andE₂).eqSymm
      (SpreadNeighborGramDeterminant.determinant _ _ _))

theorem auxiliary_signed (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] auxiliary q ≐ signed (plus (auxiliary q)) (minus (auxiliary q)) :=
  (recode_eq _ (scalar_det_canonical _ _)).eqSymm.eqTrans
    (SpreadNeighborIntegralDeterminant.determinant (metric_integral hq))

#print axioms metric_integral
#print axioms measured
#print axioms auxiliary_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
