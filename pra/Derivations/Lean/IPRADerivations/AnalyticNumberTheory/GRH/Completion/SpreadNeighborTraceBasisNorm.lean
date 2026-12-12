import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisDiscriminant

/-! The observed norm of p²·1 is f·p². This yields an
explicit natural bound for the norm part of the atlas
charge and avoids evaluating a transformed target there. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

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

open SpreadNeighborSeries.Family.Regular (targets)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianPositiveRealArithmetic (numerator)
open SourceCoefficientReductionSignedScalar (recode_code)
open SpreadNeighborDeterminantScaling (natural_mul)

def traceTargets (A : Structure) (F P : PTm 1) :=
  targetRows (targets P) (matrixProgram A (functional A F) F) F

theorem trace_target (A : Structure) (F P : PTm 1) (z : PTm n) (hf : Γ ⊢[PRAAx] le one (inst1 F z)) :
    Γ ⊢[PRAAx] inst2 (traceTargets A F P) zero z ≐ signed (inst1 F z*(inst1 P z*inst1 P z)) zero := by
  unfold traceTargets
  rw [target_rows_at,program_at]
  refine (right_map_cell _ _ _ _ _ _ _ hf (le_refl one)).eqTrans (Prf.eqTrans ?_
    ((price P (functional A F) _ z hf).eqTrans
      ((qmul_congr (trace_unit A F z) (.eqRefl _)).eqTrans (natural_mul _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_scalarData,subst_matrixAt,subst_goals,subst_inst1]
  rw [expected_at]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (unit_row _ _ _ _ _ hi) (goals_at _ _ _ _ hi)).eqTrans (qmul_recode_left _ _))

theorem read_numerator (x : PTm n) : Γ ⊢[PRAAx] numerator (fstT (signed x zero)) ≐ x := by
  have e : Γ ⊢[PRAAx] fstT (fstT (signed x zero)) ≐ pairT (monus x zero) (monus zero x) :=
    (congrFst ((fst_pair _ _).eqTrans (recode_code _))).eqTrans (fst_pair _ _)
  exact (congrMonus (SpreadNeighborSignedSquare.read_nat _) (e.sndE.eqTrans (zero_le _))).eqTrans
    (monus_zero _)

theorem numerator_at (A : Structure) (F P : PTm 1) (z : PTm n) (hf : Γ ⊢[PRAAx] le one (inst1 F z)) :
    Γ ⊢[PRAAx] numerator (fstT (inst2 (traceTargets A F P) zero z)) ≐
      inst1 F z*(inst1 P z*inst1 P z) := by
  ipra_rw [trace_target A F P z hf] using [numerator,RationalSupMetric.numeratorOf,ZT.subst]
  exact read_numerator _

#print axioms trace_target
#print axioms numerator_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
