import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionMeasure

/-! Put the rectangular Gram contraction into the square multiplication convention of the determinant criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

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

open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct scalarDot)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_left_action weight_upper subst_diagonal)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarCellsEqual)
open SpreadMatrixTrace (same subst_same read assoc pre post flip chain trace_eq tr cyclic)

def action (q : PTm n) := rightMap (front q) (dual q) (phi q) q (phi q)
ipra_subst action [subst_rightMap,subst_front,subst_dual,phi]

theorem action_product (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (matrixProduct (core q) (metric q) (phi q)) i j ≐ cell (action q) i j :=
  (product_lookup _ _ _ _ _ hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
      (right_map_assoc_at (core q) (reduction q) (dual q) _ _ q _ _ _ hi hj).eqSymm)

theorem square_product (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (matrixProduct (matrixProduct (core q) (metric q) (phi q))
      (core q) (phi q)) i j ≐ cell (rightMap (action q) (core q) (phi q) (phi q) (phi q)) i j := by
  refine (product_lookup _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hr] with [hi] using [subst_scalarData,subst_matrixProduct,subst_core,subst_metric,
    subst_action,phi]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (action_product hi hr) (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem criterion (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (matrixProduct (core q) (metric q) (phi q))
      (core q) (phi q)) (matrixProduct (diagonal (naturalPoint q) (phi q) (phi q)) (core q) (phi q))
        (phi q) := by
  ipra_enter [hi,hj] with [hq] using [subst_matrixProduct,subst_core,subst_metric,subst_naturalPoint,
    subst_diagonal,subst_cell,subst_valueEqual,phi]
  exact value_equal_of_code ((square_product hi hj).eqTrans ((contraction hq hi hj).eqTrans
    ((qmul_congr (weight_upper _ _ _ hi).eqSymm (.eqRefl _)).eqTrans
      (diagonal_left_action _ _ _ _ _ _ hi hj).eqSymm)))

theorem prime_to_of_pos {p : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (off : Γ ⊢[PRAAx] neg (rem q p ≐ zero))
    (pos : Γ ⊢[PRAAx] le one (disc q)) :
    Γ ⊢[PRAAx] neg (rem (disc q) p ≐ zero) := by
  have h := le_trans (le_succ_self one) hq
  exact SpreadNeighborDeterminantDivisor.prime_to_weak_inverse hp pos (measured h)
    (auxiliary_signed h) (criterion hq) off

#print axioms criterion
#print axioms prime_to_of_pos

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
