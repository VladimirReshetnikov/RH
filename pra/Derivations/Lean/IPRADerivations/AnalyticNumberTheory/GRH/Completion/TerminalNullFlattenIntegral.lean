import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenLast

/-! Prime integrality of the contribution of every prefix is enough
to separate out one final coupling value, even with zero weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_zero prefix_succ power)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside product_lookup product subst_product)
open RationalFiniteSum (subst_sum)
open TerminalJetChain (sum_of_zero)
open RationalPolynomialProductGaussianEmbedding (coefficient_zero coefficient_succ subst_coefficient)
open RationalGaussianRealPart (rational_sum_zero)
open TerminalJetExponential (add_zero_right)
open RationalFiniteSum (sum_well_formed)
open Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique divide_spec)
open RationalSumLinearity (scaled_term sum_homogeneous scaledBody)
open GaussianRationalFiniteProduct (offset_at)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients zero_integral padded_integral)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem path_initial_integral (p A N B w k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (pathValue A N B w zero k) := by
  ipra_cases (lt_or_le (zero*N) k) as [bad,h] with [hp]
  · exact integral_congr p (path_value_outside _ _ _ _ _ _ bad) (zero_integral p hp)
  have eq := le_antisymm (le_congr (.eqRefl _) (zero_mul _) h) (zero_le _)
  ipra_rw [eq] using [subst_integral,subst_pathValue]
  exact integral_congr p (empty_path _ _ _ _) (integral_one p hp)

theorem path_integral_step (p A N B w i k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (ih : Γ ⊢[PRAAx] integral p (pathValue A N B w i (digit B w i))) :
    Γ ⊢[PRAAx] integral p (pathValue A N B w (succ i) k) := by
  ipra_cases (eq_or_ne (pathValue A N B w (succ i) k) scalarZero) as [z,nz] with [hp,ha,ih]
  · exact integral_congr p z (zero_integral p hp)
  have e := path_last A N B w i k nz
  exact integral_congr p e.andE₂.andE₂
    (integral_multiply _ _ _ hp ih (TerminalJetExponential.read _ _ _ _ ha e.andE₂.andE₁))

theorem path_prefix_integral (p A N B w i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) :
    Γ ⊢[PRAAx] integral p (pathValue A N B w i (digit B w i)) := by
  ipra_induct_upto i using [subst_integral,subst_pathValue,subst_digit]
  · exact path_initial_integral _ _ _ _ _ _ hp
  · ipra_step [ih,_hi] with [hp,ha] using [subst_integral,subst_pathValue,subst_digit,
      Fermat.subst_prime,subst_coefficients]
    exact path_integral_step _ _ _ _ _ _ _ hp ha ih

#print axioms path_initial_integral
#print axioms path_integral_step
#print axioms path_prefix_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
