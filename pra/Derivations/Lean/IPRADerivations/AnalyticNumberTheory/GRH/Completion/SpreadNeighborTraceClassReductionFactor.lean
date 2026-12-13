import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionProduct

/-! Both rectangular restrictions of the full periodic table come from the
leading block C. Their common expression gives P = (RᵀC)R. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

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

open GaussianRationalMatrixFiniteSums (scalarDot)

def front (q : PTm n) := rightMap (core q) (reduction q) (phi q) (phi q) q
def back (q : PTm n) := rightMap (dual q) (core q) q (phi q) (phi q)

ipra_subst front [subst_rightMap,subst_core,subst_reduction,phi]
ipra_subst back [subst_rightMap,subst_dual,subst_core,phi]

theorem front_at (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (front q) i j ≐ traceProduct q i j := by
  have h := le_of_lt (in_period hq hi)
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (numerator_at j hq h))
  unfold numerator scalarDot
  ipra_qsum_congr [hr] with [hq,hi,hj,h] using [subst_scalarData,subst_core,subst_reduction,
    subst_address,TerminalVacuumZetaCoordinate.subst_data,phi]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (basis_entry hi hr) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (weight_at hq h hj hr).eqSymm))

theorem back_at (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (back q) i j ≐ traceProduct q i j := by
  have h := le_of_lt (in_period hq hj)
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ ((numerator_at i hq h).eqTrans (exchanged_product _ _ _)))
  unfold numerator scalarDot
  ipra_qsum_congr [hr] with [hq,hi,hj,h] using [subst_scalarData,subst_core,subst_dual,
    subst_address,TerminalVacuumZetaCoordinate.subst_data,phi]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (transpose_lookup _ _ _ _ _ hi hr)
      ((basis_entry hr hj).eqTrans (exchanged_product _ _ _))).eqTrans (weight_at hq h hi hr).eqSymm)

theorem factor (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (rightMap (back q) (reduction q) q (phi q) q) i j ≐ cell (full q) i j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
      ((reconstruct hq hi hj).eqTrans (full_at hq hi hj).eqSymm)))
  unfold scalarDot
  ipra_qsum_congr [hr] with [hq,hi] using [subst_scalarData,subst_back,subst_full,subst_reduction,phi]
  have e := (back_at hq hi hr).eqTrans (full_at hq hi (in_period hq hr)).eqSymm
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms front_at
#print axioms back_at
#print axioms factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
