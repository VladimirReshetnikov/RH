import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientTerms

/-! Interpolate each retained polynomial before multiplying by its left minor. -/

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
open MinorLift (bound subst_bound degrees subst_degrees degreesBody boundBody)
open private contributionBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_degree_bound (D F Q s i : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    Γ ⊢[PRAAx] le (MinorSite.degree D s i) (bound D (retainedBase D Q) F Q) := by
  let B := retainedBase D Q
  have e : Γ ⊢[PRAAx] inst2 degreesBody i (pairT D s) ≐ MinorSite.degree D s i := by
    ipra_eval [degreesBody,MinorSite.subst_degree]
  have f : Γ ⊢[PRAAx] inst2 boundBody s (pairT D B) ≐ degrees D B s := by
    ipra_eval [boundBody,subst_degrees]
  have hi' := lt_of_lt_of_le hi (le_of_lt (retained_base_bound D Q s hs))
  exact le_trans (le_congr e (.eqRefl _) (sum_term_le _ (x := pairT D s) hi'))
    (le_trans (le_congr f (.eqRefl _) (sum_term_le _ (x := pairT D B) hs)) (le_add_left _ _))

theorem stencil_row (W j U X D s i : PTm n)
    (hd : Γ ⊢[PRAAx] le (MinorSite.degree D s i) U)
    (hj : Γ ⊢[PRAAx] le (quo j W) U) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row stencilBody i (succ U) (interpolationData W j U X D s) ≐
      inst2 retainedBody i (retainedData W j X D s) := by
  refine Prf.eqTrans ?_ (retained_body_at W j X D s i).eqSymm
  have e := spaced_coeff_sum W j U (MinorSite.polynomial D s i) _
    (TerminalFillingPolynomialProduct.filling_polynomial_length _ _ _) hd hj
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) e.eqSymm)
  refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody stencilBody) _ _ _ _ ?_
  ipra_enter [_hu] using [subst_interpolationData,subst_pairT,subst_localLeft,MinorSite.subst_polynomial,subst_gate]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((stencil_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  exact qmul_congr (.eqRefl _) (MinorLift.term_at _ _ _ _ _).eqSymm

#print axioms retained_degree_bound
#print axioms stencil_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
