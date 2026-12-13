import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesGamma

/-! Supply the integrality premise from the variable and weight
coefficients before substitution, with arbitrary repeated labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open TerminalJetExponential (convolution_integral integral_power)
open RationalDeterminantPrimeIntegral (integral_sum integralTerms)
open TerminalFillingKronecker (labelRange subst_labelRange)
open private label_at from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem routed_gamma_integral (p N X Q c E A B r a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] routes A B Q r)
    (ha : Γ ⊢[PRAAx] lt a r) (hx : Γ ⊢[PRAAx] integralVariables p N X (Q*c)) :
    Γ ⊢[PRAAx] coefficients p (routedGamma p N X Q c E A a) (succ N) :=
  gamma_coefficients_integral _ _ _ _ _ _ hp hx (routed_integral_variables _ _ _ _ _ _ _
    (route_at A B Q r a f ha).andE₁ hx)

theorem chosen_integral_inputs (p N X Q c E A B r F m L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] routes A B Q r)
    (hf : Γ ⊢[PRAAx] labelRange F m r) (hx : Γ ⊢[PRAAx] integralVariables p N X (Q*c))
    (hl : Γ ⊢[PRAAx] coefficients p L m) :
    Γ ⊢[PRAAx] xiIntegralInputs p N (chosenGamma p N X Q c E A F m) L m := by
  unfold xiIntegralInputs
  ipra_enter [hi] with [hp,f,hf,hx,hl] using [subst_chosenGamma,subst_routes,subst_labelRange,
    Fermat.subst_prime,subst_integralVariables,subst_coefficients,subst_integral]
  refine .andI ?_ (TerminalJetExponential.read _ _ _ _ hl hi)
  ipra_scope i sh Δ shifting [p,N,X,Q,c,E,A,F,m]
  ipra_rw [chosen_gamma_at p' N' X' Q' c' E' A' F' m' i hi] using [subst_coefficients]
  exact routed_gamma_integral _ _ _ _ _ _ _ _ _ _ hp f (label_at _ _ _ _ hf hi) hx

theorem automatic_stride (H N k : PTm n) :
    Γ ⊢[PRAAx] le (succ (H*N)) (succ (H*N+k)) ⋏ lt k (succ (H*N+k)) :=
  .andI ((succ_monus_succ _ _).eqTrans (le_add_right _ _))
    ((succ_monus_succ _ _).eqTrans (le_add_left _ _))

#print axioms routed_gamma_integral
#print axioms chosen_integral_inputs
#print axioms automatic_stride

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
