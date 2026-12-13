import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionRead

/-! The companion reduction reproduces every periodic Ramanujan column from
its first φ(q) translates. The coefficient matrix acts on the right. -/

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

def full (q : PTm n) := form (factorScan (factorCount q) q)
def core (q : PTm n) := form (powerBasis q)
def dual (q : PTm n) := transpose (reduction q) (phi q) q

ipra_subst full [subst_form,subst_factorScan,subst_factorCount]
ipra_subst core [subst_form,subst_powerBasis]
ipra_subst dual [subst_transpose,subst_reduction,phi]

theorem in_period (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] lt i q :=
  lt_of_lt_of_le hi (AnalyticNumberTheory.SieveWeightFacts.phi_le (Common.pos_of_one_le hq))

theorem full_at (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (full q) i j ≐ traceProduct q i j := by
  have h := read_scan i j hq
  have e := Common.pos_of_one_le hq
  ipra_rw [(Division.div_mod_of_lt e hi).andE₂,(Division.div_mod_of_lt e hj).andE₂] at h using [subst_cell]
  exact h

theorem weight_at (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le i q)
    (hj : Γ ⊢[PRAAx] lt j q) (hr : Γ ⊢[PRAAx] lt r (phi q)) :
    Γ ⊢[PRAAx] inst2 (TerminalVacuumZetaCoordinate.exactBody coeffBody) r
      (TerminalVacuumZetaCoordinate.data q i (address q j)) ≐
      qmul (cell (reduction q) r j) (traceProduct q i r) := by
  refine Prf.eqTrans ?_ (qmul_congr (at_power hq hr hj).eqSymm (arithmetic_at r hq hi))
  unfold address
  ipra_eval [TerminalVacuumZetaCoordinate.exactBody,TerminalVacuumZetaCoordinate.data,
    TerminalVacuumZetaCoordinate.subst_arithmetic]

theorem reconstruct (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (rightMap (full q) (reduction q) q (phi q) q) i j ≐ traceProduct q i j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (numerator_at j hq (le_of_lt hi)))
  unfold numerator GaussianRationalMatrixFiniteSums.scalarDot
  ipra_qsum_congr [hr] with [hq,hi,hj] using [subst_scalarData,subst_full,subst_reduction,
    subst_address,TerminalVacuumZetaCoordinate.subst_data,phi]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (full_at hq hi (in_period hq hr)) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (weight_at hq (le_of_lt hi) hj hr).eqSymm))

#print axioms reconstruct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
