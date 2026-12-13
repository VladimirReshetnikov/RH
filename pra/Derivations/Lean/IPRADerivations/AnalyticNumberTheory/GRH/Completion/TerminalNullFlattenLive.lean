import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenIntegral

/-! Read the final jump directly from the index of each nonzero
weighted path and separate its scalar multiplier. -/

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

theorem live_piece (A N R w K k b : PTm n)
    (h : Γ ⊢[PRAAx] neg
      (multiply b (keepPath w (pw R K) (pathValue A N R w K k)) ≐ scalarZero)) :
    Γ ⊢[PRAAx] lt w (pw R K) ⋏ neg (pathValue A N R w K k ≐ scalarZero) := by
  ipra_cases (lt_or_le w (pw R K)) as [yes,no] with [h]
  · refine .andI yes (.impI (h.wk.impE ?_))
    exact (multiply_congr (.eqRefl _) ((select_one _ _ _ (sg_lt yes.wk)).eqTrans Prf.hyp0)).eqTrans
      (multiply_zero_right _)
  exact .botE _ (h.impE ((multiply_congr (.eqRefl _) (select_zero _ _ _ (sg_le no))).eqTrans
    (multiply_zero_right _)))

def pathMultiplier (A N R w K b : PTm n) :=
  multiply b (pathValue A N R w (pred K) (digit R w (pred K)))
ipra_subst pathMultiplier [PTm.subst_pred]

def lastJump (R w K k : PTm n) := monus k (digit R w (pred K))
ipra_subst lastJump [PTm.subst_pred]

theorem live_piece_factor (A N R w K k b : PTm n) (pos : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] neg
      (multiply b (keepPath w (pw R K) (pathValue A N R w K k)) ≐ scalarZero)) :
    Γ ⊢[PRAAx] lt (lastJump R w K k) (succ N) ⋏
      (multiply b (keepPath w (pw R K) (pathValue A N R w K k)) ≐
        multiply (pathMultiplier A N R w K b) (entry A (lastJump R w K k))) := by
  have facts := live_piece _ _ _ _ _ _ _ h
  have nz := facts.andE₂
  have e := Common.pos_of_one_le pos
  ipra_rw [e] at nz using [subst_pathValue,subst_scalarZero]
  have live := path_last A N R w (pred K) k nz
  refine .andI live.andE₂.andE₁ (Prf.eqTrans ?_ (RationalAlgebra.multiply_associative _ _ _).eqSymm)
  refine multiply_congr (.eqRefl _) ((select_one _ _ _ (sg_lt facts.andE₁)).eqTrans ?_)
  refine Prf.eqTrans ?_ live.andE₂.andE₂
  ipra_rw [e.eqSymm] using [subst_pathValue]

#print axioms live_piece
#print axioms live_piece_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
