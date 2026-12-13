import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionImpulse

/-! The full Ramanujan matrix squares to the conductor times itself, entrywise in iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 122000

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

open GaussianRationalMatrixFiniteSums (deltaSum sum_delta_canonical)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open TerminalVacuumZetaCoordinate (exactBody data subst_data)

open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianReciprocalHorner (qmul_associative)

theorem moment_at (q j C r : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody coeffBody) r (data q j (pairT C (pred q))) ≐
      qmul (coefficient C (pred q) r) (TerminalVacuumZetaCoordinate.arithmetic q j r) := by
  ipra_eval [exactBody,data,TerminalVacuumZetaCoordinate.subst_arithmetic]

theorem at_scalar (f : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] coefficient (scalar f q x) (pred q) r ≐ qmul (naturalPoint q) (inst2 f r x) := by
  let C := TerminalVacuumRamanujanPolynomial.polynomial f (pred q) x
  have e := Common.pos_of_one_le h
  have t := lt_congr (.eqRefl _) (polynomial_length (Γ:=Γ) f (pred q) x).eqSymm
    (Order.lt_succ_of_le (Common.monus_le_self _ r))
  exact (GaussianRationalCoefficientScaling.scaled_lookup C (naturalPoint q) _ t).eqTrans
    (qmul_congr (.eqRefl _) (coefficient_at f _ x r (lt_congr (.eqRefl _) e hr)))

private theorem pulse (q j i r : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody spike) r (data q j i) ≐
      qmul (inst2 spike r i) (TerminalVacuumZetaCoordinate.arithmetic q j r) := by
  ipra_eval [exactBody,data,spike,GaussianRationalFiberVandermonde.subst_delta,
    TerminalVacuumZetaCoordinate.subst_arithmetic]

  simp only [inst2,spike,GaussianRationalFiberVandermonde.subst_delta,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

theorem scalar_moment (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] moment q j (scalar spike q i) ≐ qmul (naturalPoint q) (traceProduct q j i) := by
  refine Prf.eqTrans ?_ ((sum_multiply (exactBody spike) (naturalPoint q) q (data q j i)).eqTrans
    (qmul_congr (.eqRefl _) (impulse hq hj hi)))
  unfold moment numerator
  ipra_qsum_congr [hr] with [hq] using [subst_scalar,subst_data,subst_naturalPoint]
  exact (moment_at _ _ _ _).eqTrans ((qmul_congr (at_scalar spike _ hq hr) (.eqRefl _)).eqTrans
    ((qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (pulse _ _ _ _).eqSymm)))

theorem square_moment (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (rightMap (full q) (full q) q q q) i j ≐ moment q j (transform spike q i) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  unfold moment numerator GaussianRationalMatrixFiniteSums.scalarDot
  ipra_qsum_congr [hr] with [hq,hi,hj] using [subst_scalarData,subst_transform,subst_data,subst_full]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (moment_at _ _ _ _).eqSymm)
  exact qmul_congr (((full_at hq hi hr).eqTrans (exchanged_product _ _ _)).eqTrans
    ((impulse hq hr hi).eqSymm.eqTrans (at_transform spike _ hq hr).eqSymm))
    (((full_at hq hr hj).eqTrans (exchanged_product _ _ _)).eqTrans
      (arithmetic_at _ hq (le_of_lt hj)).eqSymm)

theorem square (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (rightMap (full q) (full q) q q q) i j ≐
      qmul (naturalPoint q) (cell (full q) i j) := by
  have hp := le_trans (le_succ_self one) hq
  exact (square_moment hp hi hj).eqTrans ((equal_moments spike q i j hq hj).eqTrans
    ((scalar_moment hp hi hj).eqTrans
      (qmul_congr (.eqRefl _) ((exchanged_product _ _ _).eqTrans (full_at hp hi hj).eqSymm))))

#print axioms square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
