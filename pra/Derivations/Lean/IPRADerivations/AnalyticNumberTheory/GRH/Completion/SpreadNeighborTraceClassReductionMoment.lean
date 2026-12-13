import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionPair

/-! Shift the primitive trace tests into coordinates of the full periodic projector. -/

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

def moment (P j C : PTm n) := numerator coeffBody P j P (pairT C (pred P))
def transform (f : PTm 2) (P x : PTm n) := tracePolynomial f P (succ (pred P)) x
def scalar (f : PTm 2) (P x : PTm n) := scaledPolynomial f P (pred P) x

ipra_subst transform [subst_tracePolynomial]
ipra_subst scalar [subst_scaledPolynomial]

theorem equal_moments (f : PTm 2) (P x j : PTm n)
    (h : Γ ⊢[PRAAx] le two P) (hj : Γ ⊢[PRAAx] lt j P) :
    Γ ⊢[PRAAx] moment P j (transform f P x) ≐ moment P j (scalar f P x) := by
  have e := Common.pos_of_one_le (le_trans (le_succ_self one) h)
  have ev (C : PTm n) (len : Γ ⊢[PRAAx] length C ≐ succ (pred P)) :
      Γ ⊢[PRAAx] exactTrace (pad C (monus P j)) (pred P + monus P j) P ≐ moment P j C :=
    (trace_shift C (pred P) P j len (le_of_lt hj)).eqTrans (sum_index_congr _ e.eqSymm (.eqRefl _))
  exact (ev (transform f P x) (polynomial_length _ _ _)).eqSymm.eqTrans
    ((exact_pair f P x (monus P j) h).eqTrans (ev (scalar f P x) (scaled_length _ _ _ _)))

theorem at_transform (f : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] coefficient (transform f q x) (pred q) r ≐ numerator f q r q x := by
  have e := Common.pos_of_one_le h
  exact (coefficient_at _ _ _ r (lt_congr (.eqRefl _) e hr)).eqTrans
    ((trace_at f _ _ _ _).eqTrans (sum_index_congr _ e.eqSymm (.eqRefl _)))

#print axioms equal_moments
#print axioms at_transform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
