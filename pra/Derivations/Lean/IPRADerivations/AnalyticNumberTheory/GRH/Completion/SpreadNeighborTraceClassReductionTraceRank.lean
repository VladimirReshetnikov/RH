import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionProjection

/-! A finite rank identity for products of rectangular tables. When U = A B and U A = d A, the projection Q onto A satisfies Q U = U and U Q = d Q. Cyclicity computes the trace without spectral theory. -/

set_option autoImplicit false
set_option maxHeartbeats 218000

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

variable {A U B D M N : PTm n}

theorem compress_trace (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M N)
    (h : Γ ⊢[PRAAx] same U (rightMap A B M N M) M M)
    (g : Γ ⊢[PRAAx] same (rightMap U A M M N) (rightMap D A M M N) M N) :
    Γ ⊢[PRAAx] tr U M ≐ tr (rightMap D (onto A M N) M M M) M := by
  let Q := onto A M N
  let T := solver A M N
  have b := presented (Γ := Γ) A M N
  have left := chain (pre Q M h) (chain (preserves B M hA) (flip h))
  have right := chain (pre U M b) (chain (flip (assoc U A T M M N M))
    (chain (post T M g) (chain (assoc D A T M M N M) (pre D M (flip b)))))
  exact (trace_eq left).eqSymm.eqTrans ((cyclic Q U M M).eqTrans (trace_eq right))

def diag (d M : PTm n) := GaussianScalarDiagonalDeterminant.diagonal d M M

ipra_subst diag [subst_diagonal]

theorem scale_cell (d A : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (rightMap (diag d M) A M M M) i j ≐ qmul d (cell A i j) :=
  (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((product_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
      ((diagonal_left_action _ _ _ _ _ _ hi hj).eqTrans
        (qmul_congr (weight_upper _ _ _ hi) (.eqRefl _))))

theorem scale_trace (d A M : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap (diag d M) A M M M) M ≐ qmul d (tr A M) := by
  refine Prf.eqTrans ?_ (sum_multiply SpreadMatrixTrace.diagonal d M A)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_rightMap,subst_diag]
  rw [diagonal_at]
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  rw [diagonal_at]
  exact scale_cell _ _ hi hi

theorem trace_rank (q : PTm n) (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M M)
    (h : Γ ⊢[PRAAx] same U (rightMap A B M M M) M M)
    (g : Γ ⊢[PRAAx] same (rightMap U A M M M) (rightMap (diag (naturalPoint q) M) A M M M) M M) :
    Γ ⊢[PRAAx] tr U M ≐ naturalPoint (q * rank A M M) := by
  have projected := dimension _ _ _ (frame_shape A M M) (frame_rank A M M hA)
  exact (compress_trace hA h g).eqTrans ((scale_trace _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) projected).eqTrans (natural_point_mul _ _)))

#print axioms compress_trace
#print axioms trace_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
