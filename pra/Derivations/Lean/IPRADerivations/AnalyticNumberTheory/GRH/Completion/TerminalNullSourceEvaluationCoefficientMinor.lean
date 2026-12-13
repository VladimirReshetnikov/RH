import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientGrid

/-! The specialized filling product at a visible natural number is integral at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open MinorLift (gate subst_gate subst_spaced kernel subst_kernel)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral qIntegral_congr qIntegral_qone
  qIntegral_recode qDivisible_qnegative matIntegral subst_matIntegral matDivisible matDivisibleRow
  matDivisible_at subst_qDivisible)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open Fermat (subst_prime)

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (parity_cases digit_bound subst_count)
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open GaussianScalarDeterminant (scalarDet scalar_leibniz signed_body_at factor_body_at rawProduct
  factorBody subst_factorData)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable scalar_at)
open TerminalFillingPolynomialProduct (fillingValue scalar_column_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sign_integral (p N w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (signPoint N w) := by
  ipra_cases parity_cases N w as [even,odd] with [hp]
  · exact qIntegral_congr p (sign_even _ _ even).eqSymm (qIntegral_qone p hp)
  · exact qIntegral_congr p (sign_odd _ _ odd).eqSymm
      (qDivisible_qnegative hp (qIntegral_qone p hp))

theorem entry_product_integral (p A m w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A m m) :
    Γ ⊢[PRAAx] qIntegral p (rawProduct A m w) := by
  refine q_integral_product factorBody _ _ _ hp ?_
  ipra_enter [hi] with [h] using [subst_matIntegral,subst_factorData]
  exact qIntegral_congr _ (factor_body_at _ _ _ _).eqSymm
    (matDivisible_at h (digit_bound _ _ _ hi) hi)

theorem scalar_det_integral (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A m m) :
    Γ ⊢[PRAAx] qIntegral p (scalarDet A m) := by
  refine qIntegral_congr _ (scalar_leibniz _ _).eqSymm ?_
  refine q_integral_sum GaussianScalarDeterminant.signedBody _ _ _ hp ?_
  ipra_enter [_ht] with [hp,h] using [subst_prime,subst_matIntegral,subst_pairT,subst_count]
  exact qIntegral_congr _ (GaussianScalarDeterminant.signed_body_at _ _ _).eqSymm
    (q_integral_mul hp (sign_integral _ _ _ hp) (entry_product_integral _ _ _ _ hp h))

theorem scalar_table_integral (p E b m z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matIntegral p (scalarTable E b m (visibleNat z)) m m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp] using [subst_prime,subst_scalarTable,subst_visibleNat,
    subst_qDivisible,subst_cell]
  exact qIntegral_congr _ ((scalar_at _ _ _ _ _ _ hi hj).eqTrans
    (natural_power _ _)).eqSymm (visible_integral _ _ hp)

theorem filling_value_integral (p F b d z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qIntegral p (fillingValue F b d (visibleNat z)) := by
  refine q_integral_product TerminalFillingPolynomialProduct.scalarBody _ _ _ hp ?_
  ipra_enter [_hi] with [hp] using [subst_prime,subst_pairT,subst_visibleNat]
  exact qIntegral_congr _ (scalar_column_at _ _ _ _).eqSymm
    (scalar_det_integral _ _ _ hp (scalar_table_integral _ _ _ _ _ hp))

#print axioms sign_integral
#print axioms entry_product_integral
#print axioms scalar_det_integral
#print axioms scalar_table_integral
#print axioms filling_value_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
