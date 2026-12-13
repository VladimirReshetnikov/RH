import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenOffset

/-! Flatten the finite coupling sum at any degree into a single rational
sum. Each summand has one coefficient weight and one convolution path. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem xi_flat_prefix (p N A J B m k i : PTm n)
    (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] xiFlatSum p N A J B (repeatedCount p J m) k i ≐
      RationalFiniteSum.sum xiBody i (pairT (xiData p N A J B) k) := by
  ipra_induct_upto i using [subst_xiFlatSum,subst_repeatedCount,subst_sum,subst_pairT,subst_xiData]
  · unfold xiFlatSum
    exact (RationalSumSegments.sum_congr _ (zero_mul _) (.eqRefl _)).eqTrans
      ((rational_sum_zero _ _).eqTrans (rational_sum_zero _ _).eqSymm)
  · ipra_step [ih,ht] with [hi] using [subst_xiFlatSum,subst_repeatedCount,subst_sum,
      subst_pairT,subst_xiData]
    ipra_scope t sh Δ shifting [p,N,A,J,B,m,k]
    have cap : Δ ⊢[PRAAx] le (pw p' (entry J' t)) (repeatedCount p' J' m') :=
      le_congr (repeated_body_at _ _ _) (.eqRefl _) (term_le_sum repeatedBody (le_trans ht hi))
    unfold xiFlatSum at ih ⊢
    refine (RationalSumSegments.sum_congr _ (succ_mul _ _) (.eqRefl _)).eqTrans
      ((RationalSumSegments.split _ _ _ _).eqTrans
        (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm))
    exact RationalAlgebra.add_congr ih ((xi_flat_slice _ _ _ _ _ _ _ _ cap).eqTrans
      (xi_body_at _ _ _ _ _ _ _).eqSymm)

theorem xi_flat_at (p N A J B m k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (succ N)) :
    Γ ⊢[PRAAx] entry (xiTable p N A J B m) k ≐
      xiFlatSum p N A J B (repeatedCount p J m) k m :=
  (xi_at _ _ _ _ _ _ _ hk).eqTrans (xi_flat_prefix _ _ _ _ _ _ _ _ (le_refl _)).eqSymm

#print axioms xi_flat_prefix
#print axioms xi_flat_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
