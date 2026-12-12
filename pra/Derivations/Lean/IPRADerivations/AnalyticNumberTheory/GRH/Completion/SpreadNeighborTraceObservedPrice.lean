import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceObservedBound

/-! For a target p²·1, the price of any linear
observation depends only on its value on the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborSeries.Family.Regular (targets target_at)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_zero)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianReciprocalHorner (qmul_one_right)

theorem target_slot (P : PTm 1) (W : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (expected (targets P) W) i z ≐
      inst2 (GaussianRationalMatrixFiniteSums.deltaBody (expected (targets P) W)) i (pairT zero z) := by
  refine Prf.eqTrans ?_ (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm
  rw [expected_at,target_at]
  ipra_rcases eq_or_ne zero i as h | h
  · ipra_rw [delta_equal _ _ h] using [subst_qmul]
    exact ((qmul_commutative _ _).eqTrans (qmul_one_right _ (qmul_canonical _ _))).eqSymm
  · ipra_rw [eqb_of_ne (Order.ne_symm h),mul_zero,signed_zero,delta_unequal _ _ h]
      using [subst_qmul,subst_signed]
    exact (qmul_zero_right _).eqTrans (qmul_zero_left _).eqSymm

theorem price (P : PTm 1) (W : PTm 2) (f z : PTm n) (hf : Γ ⊢[PRAAx] lt zero f) :
    Γ ⊢[PRAAx] sum (expected (targets P) W) f z ≐
      qmul (inst2 W zero z) (signed (inst1 P z*inst1 P z) zero) := by
  have s := GaussianRationalMatrixFiniteSums.sum_delta (expected (targets P) W) f zero z hf
  refine Prf.eqTrans ?_ (s.eqTrans ?_)
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody (expected (targets P) W))
      f _ (pairT zero z) ?_
    ipra_enter [_hi]
    exact target_slot _ _ _ _
  · rw [expected_at,target_at]
    refine (recode_eq _ (qmul_canonical _ _)).eqTrans ?_
    ipra_rw [eqb_of_eq (.eqRefl zero),Common.mul_one_right] using [subst_qmul,subst_signed]

#print axioms price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
