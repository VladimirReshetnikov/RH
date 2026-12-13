import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageSquare

/-! First summing over the retained choices interpolates the combined polynomial. -/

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

def onGrid (W : PTm 2) (A b r x N P H : PTm n) := Fm.all
  (lt (var 0) (Syn.shift (succ H)) ⟶
    evaluate (Syn.shift P) (gridPoint (var 0)) ≐ sum (samples W) (Syn.shift N)
      (pairT (gridPoint (var 0)) (data (Syn.shift A) (Syn.shift b) (Syn.shift r) (Syn.shift x))))
ipra_subst onGrid [Syn.subst_shift,Syn.shift_subst]

theorem read_rows (W : PTm 2) (A b r x N P H e : PTm n)
    (hlen : Γ ⊢[PRAAx] length P ≐ succ (bufferDegree P))
    (hP : Γ ⊢[PRAAx] le (bufferDegree P) H) (he : Γ ⊢[PRAAx] le e H)
    (h : Γ ⊢[PRAAx] onGrid W A b r x N P H) :
    Γ ⊢[PRAAx] recode (coefficient P e) ≐ rowFirst (square W) (succ H) N (packed A b r x H e) := by
  refine (interpolate_coefficient P H e hlen hP he).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_packed,subst_pairT]
  rw [← GaussianRationalFubini.row_sum_body_at]
  refine (contribution_at _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((row_sum_at _ _ _ _).eqTrans (square_row _ _ _ _ _ _ _ _ _)).eqSymm
  exact qmul_congr (.eqRefl _) (h.allOpen.wk.impE hs)

#print axioms read_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
