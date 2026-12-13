import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageSquare

/-! Each column interpolates one polynomial before weighting its coefficient. -/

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

theorem rotate (w v a : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul w v) ≐ qmul w (qmul v a) :=
  (qmul_commutative _ _).eqTrans (qmul_associative _ _ _)

theorem column_entry_at (W : PTm 2) (A b r x H e i s : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody (square W)) s (pairT i (packed A b r x H e)) ≐
      inst2 (multiplyBody contributionBody) s
        (pairT (scalar W i x) (pairT (rowPolynomial A b r i) (pairT H e))) := by
  refine (column_entry _ _ _ _).eqTrans ((square_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_congr (.eqRefl _) (sample_at _ _ _ _ _ _ _)).eqTrans ((rotate _ _ _).eqTrans ?_)
  exact ((multiply_body_at _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (contribution_at _ _ _ _))).eqSymm

theorem square_column (W : PTm 2) (A b r x H e i : PTm n)
    (bound : Γ ⊢[PRAAx] le (bufferDegree (rowPolynomial A b r i)) H)
    (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (square W) i (succ H) (packed A b r x H e) ≐
      inst2 (terms W) i (pairT e (data A b r x)) := by
  refine Prf.eqTrans ?_ (term_at _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (qmul_recode_right _ _)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (interpolate_coefficient _ _ _
    (filling_polynomial_length _ _ _) bound he).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hs] using [subst_packed,subst_pairT,subst_rowPolynomial,subst_scalar]
  rw [← GaussianRationalFubini.column_body_at]
  exact column_entry_at _ _ _ _ _ _ _ _ _

#print axioms rotate
#print axioms column_entry_at
#print axioms square_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
