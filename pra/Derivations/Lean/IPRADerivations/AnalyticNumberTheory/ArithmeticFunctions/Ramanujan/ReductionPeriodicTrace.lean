import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ReductionCriterion
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorTraceRank

/-! Trace cyclicity moves C R Rᵀ to Rᵀ C R. Every diagonal entry contributes the actual totient. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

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

open GaussianRationalRightMapComposition (dot_column columnVector)
open GaussianRationalRightMapRank (right_map_dot)
open GaussianRationalRowElimination (subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalFullRowInverse (inverse)
open GaussianRationalPivotRowBasis (pivotRows)
open SpreadPivotCoordinates (frame_shape frame_rank)
open SpreadProjectorSize (onto subst_onto)
open SpreadProjectorImage (fixed_image)
open SpreadMatrixTrace (same subst_same read assoc pre post flip chain trace_eq tr cyclic)

open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianScalarDiagonalDeterminant (diagonal_left_action weight_upper subst_diagonal)
open GaussianRationalMatrixFiniteSums (product_lookup)
open SpreadMatrixTrace (diagonal_at dimension ones)

open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadNeighborCoefficientCount (natural_signed)
open SpreadNeighborCyclotomic (diagonal_phi)
open SourceCoefficientReductionSignedScalar (signed_canonical)
open SpreadNeighborDeterminantDivisor (signed_balance)

theorem natural_injective {a b : PTm n} (h : Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b) :
    Γ ⊢[PRAAx] a ≐ b :=
  (add_zero a).eqSymm.eqTrans ((signed_balance
    ((natural_signed a).eqSymm.eqTrans (h.eqTrans (natural_signed b)))).eqTrans (add_zero b))

theorem periodic_trace (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] tr (full q) q ≐ naturalPoint (q * phi q) := by
  refine Prf.eqTrans ?_ ((sum_multiply qone (naturalPoint (phi q)) q zero).eqTrans
    ((qmul_congr (.eqRefl _) (ones q)).eqTrans
      ((qmul_commutative _ _).eqTrans (natural_point_mul _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_full,subst_naturalPoint,phi]
  rw [diagonal_at]
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  simp only [inst2,subst_qone]
  have e := (full_at hq hi hi).eqTrans (diagonal_phi _ hq)
  exact e.eqTrans ((qmul_one_right _ (signed_canonical _ _)).eqSymm.eqTrans
    (qmul_congr (natural_signed _).eqSymm (.eqRefl _)))

theorem action_trace (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] tr (action q) (phi q) ≐ naturalPoint (q * phi q) := by
  refine (cyclic (front q) (dual q) (phi q) q).eqTrans
    ((trace_eq (assoc (dual q) (core q) (reduction q) q (phi q) (phi q) q)).eqSymm.eqTrans
      (Prf.eqTrans ?_ (periodic_trace hq)))
  apply trace_eq
  ipra_enter [hi,hj] with [hq] using [subst_rightMap,subst_cell,subst_full,subst_core,subst_dual,
    subst_reduction,phi]
  exact factor hq hi hj

#print axioms periodic_trace
#print axioms action_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
