import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantPrimeIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientGrid

/-! The specialized filling product at a visible natural number is integral at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadCodedPAdicIntegrality (qIntegral qIntegral_congr matIntegral matDivisible matDivisibleRow subst_qDivisible)
open GaussianPolynomialDeterminantTerms (subst_cell)
open Primes (prime)
open Fermat (subst_prime)

open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable scalar_at)
open TerminalFillingPolynomialProduct (fillingValue scalar_column_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (sign_integral entry_product_integral scalar_det_integral)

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

#print axioms scalar_table_integral
#print axioms filling_value_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
