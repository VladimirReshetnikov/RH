import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionCriterion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorImage

/-! The column projection Q of A has a computed expression A T. It fixes each product A B on the left. Both identities use rectangular maps before passing to traces. -/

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

variable {A M N K : PTm n}

theorem core_shape (q : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalRowElimination.shape (core q) (phi q) (phi q) := by
  unfold core powerBasis SpreadNeighborCyclotomic.restrict SpreadNeighborCyclotomic.merge
  ipra_rw [SpreadNeighborCyclotomic.form_at] using [subst_shape]
  exact GaussianRationalFiberVandermonde.table_scalar_shape _ _ _ _

def solver (A M N : PTm n) :=
  let r := rank A M N
  let F := SpreadPivotCoordinates.frame A M N
  rightMap (inverse (pivotRows A M N) r N) (SpreadOrthogonalProjector.dual F M r) N r M

theorem presented (A M N : PTm n) :
    Γ ⊢[PRAAx] same (onto A M N) (rightMap A (solver A M N) M N M) M M :=
  assoc A _ _ M N (rank A M N) M

theorem preserved (B : PTm n) (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rightMap (rightMap (onto A M N) A M M N) B M N K) i j ≐
      cell (rightMap A B M N K) i j := by
  let y := columnVector B N j
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((dot_column _ _ _ _ _).eqSymm.eqTrans ((right_map_dot _ _ _ _ _ y _ hi).eqTrans ?_))
  exact (fixed_image A M N y i hA hi).eqTrans
    ((dot_column _ _ _ _ _).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)

theorem preserves (B K : PTm n) (hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A M N) :
    Γ ⊢[PRAAx] same (rightMap (onto A M N) (rightMap A B M N K) M M K)
      (rightMap A B M N K) M K := by
  refine chain (flip (assoc _ _ _ _ _ _ _)) ?_
  ipra_enter [hi,hj] with [hA] using [subst_cell,subst_shape,subst_rightMap,subst_onto]
  exact preserved _ hA hi hj

#print axioms core_shape
#print axioms presented
#print axioms preserves

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
