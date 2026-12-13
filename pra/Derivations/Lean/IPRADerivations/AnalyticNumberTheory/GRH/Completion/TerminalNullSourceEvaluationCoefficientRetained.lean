import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientColumn

/-! Recover the actual interpolation row from the spaced coefficients of the retained family. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open MinorLift (gate subst_gate subst_spaced kernel subst_kernel)
open MinorSite (localLeft subst_localLeft polynomial subst_polynomial subst_degree)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry rowSumBody columnSumBody
  row_sum_at column_sum_at rowFirst columnFirst fubini)
open GaussianRationalFiniteSum (multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open MinorLift (bound subst_bound)
open MinorSite (subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stencil_rows (W j F Q X D s : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hj : Γ ⊢[PRAAx] lt j F) (hs : Γ ⊢[PRAAx] lt s Q) :
    let U := bound D (retainedBase D Q) F Q
    Γ ⊢[PRAAx] rowFirst stencilBody (retainedSize D s) (succ U) (interpolationData W j U X D s) ≐
      retainedCoefficient W j X D s := by
  intro U
  have small : Γ ⊢[PRAAx] le (quo j W) U := by
    have e := Division.mul_quo_le (x := j) (Common.pos_of_one_le hW)
    have a := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo j W) hW)) e
    exact le_trans a (le_trans (le_of_lt hj) (le_add_right _ _))
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowSumBody stencilBody) _ _ _ _ ?_
  unfold U at small ⊢
  ipra_enter [hi] with [hs,small] using [subst_pairT,subst_interpolationData,subst_retainedData,
    subst_retainedSize,subst_retainedBase,subst_bound]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at _ _ _ _).eqTrans (stencil_row _ _ _ _ _ _ _
    (retained_degree_bound _ _ _ _ _ hs hi) small)

theorem interpolation_eq_retained (W j F Q X D s : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hj : Γ ⊢[PRAAx] lt j F) (hs : Γ ⊢[PRAAx] lt s Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    Γ ⊢[PRAAx] interpolation W j (bound D (retainedBase D Q) F Q) X D s ≐
      retainedCoefficient W j X D s := by
  refine Prf.eqTrans ?_ (stencil_rows W j F Q X D s hW hj hs)
  refine Prf.eqTrans ?_ (GaussianRationalFubini.fubini _ _ _ _).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded interpolationBody (columnSumBody stencilBody) _ _ _ ?_
  ipra_enter [_hu] with [hs,ok] using [subst_pairT,subst_interpolationData,subst_retainedSize,
    subst_retainedBase,subst_bound,subst_valid]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact ((column_sum_at _ _ _ _).eqTrans
    (stencil_column _ _ _ _ _ _ _ (MinorSite.valid_at _ _ _ ok hs))).eqSymm

#print axioms stencil_rows
#print axioms interpolation_eq_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
