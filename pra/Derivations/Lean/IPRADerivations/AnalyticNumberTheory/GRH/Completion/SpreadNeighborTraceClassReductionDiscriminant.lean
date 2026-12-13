import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionPeriodicTrace

/-! The actual cyclotomic trace determinant is positive and is a unit at every prime away from the conductor. Compare the two computations of the trace of C R Rᵀ and cancel q to obtain full rank. -/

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

open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)
open SourceCoefficientReductionSignedScalar (signed_zero signed_congr_parts)

theorem action_image (q : PTm n) :
    Γ ⊢[PRAAx] same (action q) (rightMap (core q) (metric q) (phi q) (phi q) (phi q))
      (phi q) (phi q) :=
  assoc (core q) (reduction q) (dual q) (phi q) (phi q) q (phi q)

theorem action_on_core (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] same (rightMap (action q) (core q) (phi q) (phi q) (phi q))
      (rightMap (diag (naturalPoint q) (phi q)) (core q) (phi q) (phi q) (phi q)) (phi q) (phi q) := by
  ipra_enter [hi,hj] with [hq] using [subst_cell,subst_rightMap,subst_diag,subst_action,subst_core,
    subst_naturalPoint,phi]
  exact (contraction hq hi hj).eqTrans (scale_cell _ _ hi hj).eqSymm

theorem core_rank (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rank (core q) (phi q) (phi q) ≐ phi q := by
  have hp := le_trans (le_succ_self one) hq
  have e := trace_rank q (core_shape q) (action_image q) (action_on_core hq)
  exact Common.mul_cancel_eq (Common.pos_of_one_le hp)
    (natural_injective (e.eqSymm.eqTrans (action_trace hp)))

theorem disc_positive (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] le one (disc q) := by
  have d := measured (le_trans (le_succ_self one) hq)
  have nz := scalar_det_nonzero_of_rank _ _ (core_shape q) (core_rank hq)
  ipra_rcases zero_or_succ (disc q) as e | e with [d,nz]
  · exact .botE _ (nz.impE (d.eqTrans ((signed_congr_parts e (.eqRefl zero)).eqTrans signed_zero)))
  exact Common.one_le_of_pos e

theorem prime_to {p : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (off : Γ ⊢[PRAAx] neg (rem q p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (disc q) p ≐ zero) :=
  prime_to_of_pos hq hp off (disc_positive hq)

#print axioms core_rank
#print axioms disc_positive
#print axioms prime_to

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
