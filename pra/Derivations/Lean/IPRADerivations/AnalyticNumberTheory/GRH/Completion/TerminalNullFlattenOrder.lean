import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenLast

/-! On each surviving path the last jump has degree at least the
initial order u. This lower bound holds before summing over paths. -/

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

open TerminalJetExponential (starts subst_starts starts_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem path_order_next (A N B w i k u : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) u)
    (ih : Γ ⊢[PRAAx] neg (pathValue A N B w i (digit B w i) ≐ scalarZero) ⟶
      le (i*u) (digit B w i))
    (nz : Γ ⊢[PRAAx] neg (pathValue A N B w (succ i) k ≐ scalarZero)) :
    Γ ⊢[PRAAx] le (succ i*u) k := by
  let d := digit B w i
  have h := path_last A N B w i k nz
  have live := h.andE₂.andE₂
  have prev := ih.impE (.impI (nz.wk.impE (live.wk.eqTrans
    ((multiply_congr Prf.hyp0 (.eqRefl _)).eqTrans (multiply_zero_left _)))))
  ipra_cases (lt_or_le (monus k d) u) as [bad,ok] with [ha,h,nz,prev]
  · have z := starts_at A (succ N) u (monus k d) ha h.andE₂.andE₁ bad
    exact .botE _ (nz.impE (h.andE₂.andE₂.eqTrans
      ((multiply_congr (.eqRefl _) z).eqTrans (multiply_zero_right _))))
  exact le_congr (succ_mul i u).eqSymm (eq_add_of_le h.andE₁).eqSymm (add_le_add₂ prev ok)

theorem path_order_prefix (A N B w i u : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) u) :
    Γ ⊢[PRAAx] neg (pathValue A N B w i (digit B w i) ≐ scalarZero) ⟶
      le (i*u) (digit B w i) := by
  ipra_induct_upto i using [subst_pathValue,subst_digit,subst_scalarZero]
  · exact .impI (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _))
  · ipra_step [ih,_hi] with [ha] using [subst_pathValue,subst_digit,subst_scalarZero,subst_starts]
    exact .impI (path_order_next _ _ _ _ _ _ _ ha.wk ih.wk Prf.hyp0)

theorem path_order (A N B w i k u : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) u)
    (nz : Γ ⊢[PRAAx] neg (pathValue A N B w i k ≐ scalarZero)) :
    Γ ⊢[PRAAx] le (i*u) k := by
  ipra_cases (zero_or_succ i) as [z,h] with [ha,nz]
  · exact le_congr ((congrMul z (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _) (zero_le _)
  · ipra_rw [h] at nz using [subst_pathValue,subst_scalarZero]
    ipra_rw [h]
    exact path_order_next _ _ _ _ _ _ _ ha (path_order_prefix _ _ _ _ _ _ ha) nz

#print axioms path_order_next
#print axioms path_order_prefix
#print axioms path_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
