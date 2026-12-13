import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageSamples

/-! Arrange the interpolation grid with samples along rows and retained terms along columns. -/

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

def inverse (H e s : PTm n) := inverseCoefficient (grid H) e s
ipra_subst inverse [subst_inverseCoefficient,subst_grid]

def packed (A b r x H e : PTm n) := pairT (data A b r x) (pairT H e)
ipra_subst packed

def square (W : PTm 2) : PTm 3 :=
  let p := fstT (var 2)
  let he := sndT (var 2)
  qmul (inverse (fstT he) (sndT he) (var 0))
    (scalar (samples W) (var 1) (pairT (gridPoint (var 0)) p))

theorem square_at (W : PTm 2) (A b r x H e s i : PTm n) :
    Γ ⊢[PRAAx] inst3 (square W) s i (packed A b r x H e) ≐
      qmul (inverse H e s) (scalar (samples W) i (pairT (gridPoint s) (data A b r x))) := by
  ipra_eval [square,packed,subst_qmul,subst_inverse,subst_pairT,subst_gridPoint,subst_scalar]

theorem square_row (W : PTm 2) (A b r x H e s N : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row (square W) s N (packed A b r x H e) ≐
      qmul (inverse H e s) (sum (samples W) N (pairT (gridPoint s) (data A b r x))) := by
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_packed,subst_inverse,subst_pairT,subst_data,subst_gridPoint]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry _ _ _ _).eqTrans ((square_at _ _ _ _ _ _ _ _ _).eqTrans
    (multiply_body_at _ _ _ _).eqSymm)

#print axioms square_at
#print axioms square_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
