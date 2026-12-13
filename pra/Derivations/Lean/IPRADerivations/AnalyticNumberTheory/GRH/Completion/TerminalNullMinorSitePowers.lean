import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteCoefficients
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-! Evaluate the ascending coefficient tables by a rectangular matrix of grid powers.
The interpolation horizon and the number of evaluation nodes may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount compactActionData subst_compactActionData)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow agreement_at)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerExpansion (term_body_at)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open TerminalFillingPaddedCoefficients (paddedBuffer subst_paddedBuffer padded_value padded_exponent_at)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial
  filling_polynomial_length filling_polynomial_value)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at
  bufferDegree subst_bufferDegree commonHorizon degree_le_common_left degree_le_common_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerBody : PTm 3 := power (gridPoint (var 1)) (var 0)

def powers (H K : PTm n) := table powerBody (succ H) (succ K) zero
ipra_subst powers

theorem power_at (H K e j : PTm n) (he : Γ ⊢[PRAAx] lt e (succ H))
    (hj : Γ ⊢[PRAAx] lt j (succ K)) :
    Γ ⊢[PRAAx] cell (powers H K) e j ≐ power (gridPoint j) e := by
  refine (table_lookup powerBody _ _ _ _ _ he hj).eqTrans ?_
  ipra_eval [powerBody,subst_power,subst_gridPoint]

theorem grid_from_coefficients_at (F b d R H K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j (succ K))
    (bound : Γ ⊢[PRAAx] le (bufferDegree (fillingPolynomial (entry F i) b d)) H) :
    Γ ⊢[PRAAx] cell (fillingGrid F b d R K) i j ≐
      scalarDot (coefficientTable F b d R H) (powers H K) (succ H) i j := by
  let C := fillingPolynomial (entry F i) b d
  refine (filling_grid_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (filling_polynomial_value _ _ _ _).eqSymm.eqTrans ?_
  refine (padded_value C H (gridPoint j) (filling_polynomial_length _ _ _) bound).eqSymm.eqTrans ?_
  refine (evaluate_power_sum (paddedBuffer C H) H (gridPoint j) (GaussianPolynomialDegreePadding.padded_length _ _ _ _ _)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [he] with [hi,hj] using [C,GaussianRationalPowerExpansion.subst_data,
    subst_paddedBuffer,subst_entry,subst_fillingPolynomial,subst_gridPoint,
    subst_scalarData,subst_coefficientTable,subst_powers]
  have h := Order.le_of_lt_succ he
  refine (term_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact qmul_congr ((padded_exponent_at _ _ _ h).eqTrans (coefficient_table_at _ _ _ _ _ _ _ hi h).eqSymm)
    (power_at _ _ _ _ he hj).eqSymm

#print axioms power_at
#print axioms grid_from_coefficients_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
