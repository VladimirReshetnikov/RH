import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionTrace

/-! The shifted trace of a reduced monomial is exactly a residue-difference
entry of the full periodic table. This applies at every positive conductor. -/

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

ipra_subst degree [phi]
ipra_subst actual [exactTrace,GaussianRationalFiniteSum.subst_sum,subst_degree,subst_shifted]

theorem exact_at (j b : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] actual q j b ≐ arithmetic q (j+b) := by
  ipra_rw [Common.pos_of_one_le hq] using [subst_actual,subst_arithmetic]
  exact exact_shift _ _ _

theorem period_trace (j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] le i q) :
    Γ ⊢[PRAAx] arithmetic q (j+monus q i) ≐ traceProduct q i j := by
  have shift : Γ ⊢[PRAAx] rem (j+monus q i+i) q ≐ rem j q := by
    refine (congrAp2 remF ?_ (.eqRefl q)).eqTrans (rem_add_mul' (q := one) (Common.pos_of_one_le hq))
    exact (by ipra_ring : Γ ⊢[PRAAx] j+monus q i+i ≐ j+(i+monus q i)).eqTrans
      ((congrAdd (.eqRefl _) (eq_add_of_le hi).eqSymm).eqTrans (by ipra_ring))
  refine (signed_difference _ _).eqTrans ((unit_parts _ hq).eqSymm.eqTrans
    ((translated_product _ _ i).eqSymm.eqTrans ((read_scan _ _ hq).eqSymm.eqTrans ?_)))
  ipra_rw [shift] using [subst_cell]
  exact (read_scan _ _ hq).eqTrans (exchanged_product _ _ _)

theorem arithmetic_at (j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] le i q) :
    Γ ⊢[PRAAx] TerminalVacuumZetaCoordinate.arithmetic q i j ≐ traceProduct q i j := by
  have e : Γ ⊢[PRAAx] exponent q i j ≐ j+monus q i :=
    add_right_cancel ((exponent_read q i j hi).eqTrans
      ((congrAdd (.eqRefl _) (eq_add_of_le hi)).eqTrans (by ipra_ring)))
  change Γ ⊢[PRAAx] arithmetic q (exponent q i j) ≐ _
  ipra_rw [e] using [subst_arithmetic]
  exact period_trace j hq hi

def address (q j : PTm n) := pairT (powers q j) (pred (phi q))
ipra_subst address [subst_powers,phi]

theorem numerator_at (j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le i q) :
    Γ ⊢[PRAAx] numerator coeffBody q i (phi q) (address q j) ≐ traceProduct q i j := by
  have e := Common.pos_of_one_le (totient_positive q hq)
  have read := TerminalVacuumCyclotomicShiftedTrace.trace_shift (powers q j) (pred (phi q)) q i
    ((size q j).eqTrans e) hi
  exact (sum_index_congr _ e (.eqRefl _)).eqTrans (read.eqSymm.eqTrans
    ((exact_at j (monus q i) hq).eqTrans (period_trace _ hq hi)))

#print axioms numerator_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
