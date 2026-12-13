import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionSquare

/-! Contract the full Ramanujan projection to C R Rᵀ C = q C using the integral power reduction matrix. -/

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

open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMatrixFiniteSums (scalarDot)

theorem restrict_square (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (rightMap (front q) (back q) (phi q) q (phi q)) i j ≐
      cell (rightMap (full q) (full q) q q q) i j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ (in_period hq hi) (in_period hq hj)).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hr] with [hq,hi,hj] using [subst_scalarData,subst_front,subst_back,subst_full,phi]
  have f := (front_at hq hi hr).eqTrans (full_at hq (in_period hq hi) hr).eqSymm
  have b := (back_at hq hr hj).eqTrans (full_at hq hr (in_period hq hj)).eqSymm
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr f b).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem contraction (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (rightMap (rightMap (front q) (dual q) (phi q) q (phi q))
      (core q) (phi q) (phi q) (phi q)) i j ≐ qmul (naturalPoint q) (cell (core q) i j) := by
  have hp := le_trans (le_succ_self one) hq
  have fi := in_period hp hi
  have fj := in_period hp hj
  refine (right_map_assoc_at (front q) (dual q) (core q) _ q _ _ _ _ hi hj).eqTrans
    ((restrict_square hp hi hj).eqTrans ((square hq fi fj).eqTrans ?_))
  exact qmul_congr (.eqRefl _) ((full_at hp fi fj).eqTrans (basis_entry hi hj).eqSymm)

#print axioms contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
