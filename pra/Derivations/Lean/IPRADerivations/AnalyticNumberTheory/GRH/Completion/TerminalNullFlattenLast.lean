import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenXi

/-! On a live path the last factor is an actual coefficient of A.
Its index is the difference between the terminal degree and the last digit. -/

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

theorem path_value_next (A N B w i k : PTm n) (hk : Γ ⊢[PRAAx] le k (succ i*N)) :
    let d := digit B w i
    Γ ⊢[PRAAx] pathValue A N B w (succ i) k ≐
      multiply (pathValue A N B w i d) (jumpValue A N d k) := by
  intro d
  refine (path_step _ _ _ _ _ hk).eqTrans ?_
  ipra_rw [path_state_next,fst_pair,snd_pair] using [subst_jumpValue,subst_multiply,subst_fstT,subst_sndT]

theorem path_last (A N B w i k : PTm n)
    (nz : Γ ⊢[PRAAx] neg (pathValue A N B w (succ i) k ≐ scalarZero)) :
    let d := digit B w i
    Γ ⊢[PRAAx] le d k ⋏ lt (monus k d) (succ N) ⋏
      (pathValue A N B w (succ i) k ≐ multiply (pathValue A N B w i d) (entry A (monus k d))) := by
  intro d
  ipra_cases (lt_or_le (succ i*N) k) as [high,low] with [nz]
  · exact .botE _ (nz.impE (path_value_outside _ _ _ _ _ _ high))
  have eq := path_value_next A N B w i k low
  ipra_cases (lt_or_le k d) as [back,forward] with [eq,nz]
  · exact .botE _ (nz.impE (eq.eqTrans ((multiply_congr (.eqRefl _) (jump_back A N d k back)).eqTrans
      (multiply_zero_right _))))
  have step := eq.eqTrans (multiply_congr (.eqRefl _) (jump_live A N d k forward))
  refine .andI forward ?_
  ipra_cases (lt_or_le (monus k d) (succ N)) as [live,bad] with [step,nz]
  · exact .andI live (step.eqTrans (multiply_congr (.eqRefl _) (padded_inside _ _ _ live)))
  exact .botE _ (nz.impE (step.eqTrans ((multiply_congr (.eqRefl _) (padded_outside _ _ _ bad)).eqTrans
    (multiply_zero_right _))))

#print axioms path_value_next
#print axioms path_last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
