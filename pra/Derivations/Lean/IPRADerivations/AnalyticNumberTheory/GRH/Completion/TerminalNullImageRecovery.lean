import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageColumns

/-! Interchange the interpolation sum with the finite sum of filling polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiplyBody multiply_body_at)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial coefficient subst_coefficient
  listHorizon subst_listHorizon bufferDegree subst_bufferDegree degree_le_list_horizon)
open GaussianRationalFiniteGridIdentity (grid gridPoint subst_gridPoint subst_grid)
open GaussianRationalLagrangeCardinals (inverseCoefficient subst_inverseCoefficient)
open GaussianRationalFubini (rowFirst columnFirst row_entry column_entry row_sum_at column_sum_at
  rowBody columnBody rowSumBody columnSumBody)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open TerminalFillingPaddedCoefficients (interpolate_coefficient)
open private contributionBody contribution_at gridContribution from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients
open TerminalFillingPolynomialProduct (filling_polynomial_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_columns (W : PTm 2) (A b r x N H e : PTm n)
    (bound : Γ ⊢[PRAAx] le (listHorizon A b r N) H) (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] columnFirst (square W) (succ H) N (packed A b r x H e) ≐
      sum (terms W) N (pairT e (data A b r x)) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [bound,he] using [subst_packed,subst_pairT,subst_data,subst_listHorizon]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (column_sum_at _ _ _ _).eqTrans (square_column _ _ _ _ _ _ _ _
    (le_trans (degree_le_list_horizon _ _ _ _ _ hi) bound) he)

theorem recover (W : PTm 2) (A b r x N P H e : PTm n)
    (hlen : Γ ⊢[PRAAx] length P ≐ succ (bufferDegree P))
    (hP : Γ ⊢[PRAAx] le (bufferDegree P) H)
    (bound : Γ ⊢[PRAAx] le (listHorizon A b r N) H) (he : Γ ⊢[PRAAx] le e H)
    (h : Γ ⊢[PRAAx] onGrid W A b r x N P H) :
    Γ ⊢[PRAAx] recode (coefficient P e) ≐ sum (terms W) N (pairT e (data A b r x)) :=
  (read_rows _ _ _ _ _ _ _ _ _ hlen hP he h).eqTrans
    ((GaussianRationalFubini.fubini _ _ _ _).eqTrans (read_columns _ _ _ _ _ _ _ _ bound he))

#print axioms read_columns
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
