import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisFunctional

/-! Compute the discriminant from the trace of multiplication.
A Gram presentation supplies nonnegativity by Cauchy–Binet.
Only strict positivity of the computed integer is still
needed for inversion. -/

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborIntegral (integer subst_integer integral subst_integral)
open SpreadNeighborDiscriminantScalar (integer_signed)
open SpreadNeighborIntegralProduct (total)
open SpreadNeighborTraceFamily.Family (discriminantOf integral_det)
open GaussianPositiveRealArithmetic (positive_congr)

open GaussianScalarDeterminant (scalarDet)
open SpreadMatrixTrace (same)
open SpreadOrthogonalProjector (gram)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr)
open SourceCoefficientReductionSignedScalar (signed_congr signed_one signed_add)

def discriminant (A : Structure) (F : PTm 1) (z : PTm n) :=
  discriminantOf (traceMatrix A F z) (inst1 F z)

ipra_subst discriminant [SpreadNeighborTraceFamily.Family.subst_discriminantOf,subst_traceMatrix,subst_inst1]

theorem determinant (A : Structure) (F : PTm 1) (H b z : PTm n)
    (h : Γ ⊢[PRAAx] same (traceMatrix A F z) (gram H b (inst1 F z)) (inst1 F z) (inst1 F z)) :
    Γ ⊢[PRAAx] scalarDet (traceMatrix A F z) (inst1 F z) ≐ signed (discriminant A F z) zero :=
  integral_det (integral_matrix A F z)
    (positive_congr (SpreadNeighborDeterminantPull.congr h).eqSymm
      (SpreadNeighborGramDeterminant.determinant H b (inst1 F z)))

theorem ones (f : PTm n) :
    Γ ⊢[PRAAx] sum qone f zero ≐ signed f zero := by
  ipra_binduct_upto f using [subst_sum,subst_signed]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans signed_zero.eqSymm
  · ipra_step [ih,_hi] using [subst_sum,subst_signed]
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih ?_).eqTrans ((signed_add _ _ one zero).eqTrans (signed_congr (by ipra_ring))))
    simp only [inst2,subst_qone]
    exact signed_one.eqSymm

theorem trace_unit (A : Structure) (F : PTm 1) (z : PTm n) :
    Γ ⊢[PRAAx] inst2 (functional A F) zero z ≐ signed (inst1 F z) zero := by
  rw [functional_at]
  refine Prf.eqTrans ?_ (ones _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_inst1]
  simp only [inst2,subst_qone]
  exact (diagonal_at _ _ _ _).eqTrans
    ((unit_coefficient _ _ _ _).eqTrans (delta_equal _ _ (.eqRefl _)))

#print axioms determinant
#print axioms trace_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
