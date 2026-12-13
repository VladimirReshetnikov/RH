import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSelected

/-! The routed polynomial substitutions preserve coefficientwise
integrality. Each gamma coefficient is the finite sum of integral
convolutions of integral powers. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralVariables (p N X h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    coefficients (Syn.shift p) (entry (Syn.shift X) (var 0)) (succ (Syn.shift N)))
ipra_subst integralVariables [Syn.subst_shift,Syn.shift_subst]

theorem integral_variable (p N X h i : PTm n)
    (hx : Γ ⊢[PRAAx] integralVariables p N X h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] coefficients p (entry X i) (succ N) := by
  ipra_elim hx at i with [hi] using [integralVariables,subst_coefficients,subst_entry]

theorem routed_integral_variables (p N X Q c P B : PTm n)
    (f : Γ ⊢[PRAAx] siteMap P B Q)
    (hx : Γ ⊢[PRAAx] integralVariables p N X (Q*c)) :
    Γ ⊢[PRAAx] integralVariables p N (routedSeries X Q c P) (Q*c) := by
  unfold integralVariables
  ipra_enter [hi] with [f,hx] using [subst_routedSeries,subst_siteMap,subst_integralVariables,subst_coefficients]
  ipra_rw [routed_at (Syn.shift X) _ _ (Syn.shift P) _ hi] using [subst_coefficients]
  exact integral_variable _ _ _ _ _ hx (routed_index_lt _ _ _ _ _ f hi)

theorem gamma_coefficients_integral (p e N X Y h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integralVariables p N X h)
    (hy : Γ ⊢[PRAAx] integralVariables p N Y h) :
    Γ ⊢[PRAAx] coefficients p (gammaTable p e N X Y h) (succ N) := by
  unfold coefficients
  ipra_enter [hk] with [hp,hx,hy] using [Fermat.subst_prime,subst_integralVariables,subst_integral,subst_gammaTable]
  refine integral_congr _ (gamma_at _ _ _ _ _ _ _ hk) (integral_sum _ _ _ _ hp ?_)
  unfold integralTerms
  ipra_enter [hi] with [hp,hx,hy] using [Fermat.subst_prime,subst_integralVariables,subst_integral,subst_pairT,
    subst_linkData]
  refine integral_congr _ (link_body_at _ _ _ _ _ _ _) ?_
  exact convolution_integral _ _ _ _ _ _ hp (integral_power _ _ _ _ hp (integral_variable _ _ _ _ _ hx hi))
    (integral_variable _ _ _ _ _ hy hi)

#print axioms integral_variable
#print axioms routed_integral_variables
#print axioms gamma_coefficients_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
