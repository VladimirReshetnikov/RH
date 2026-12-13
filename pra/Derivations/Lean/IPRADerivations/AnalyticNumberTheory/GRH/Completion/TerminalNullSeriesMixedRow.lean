import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedJump

/-! Contract one row of the two-increment array, keeping the original
product program as the inner convolution. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalFiniteSum (subst_sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at contribution_inside contribution_outside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding (contributionBody)
open GaussianRationalPolynomialProduct (data subst_data)
open RationalArithmetic (select_zero select_one)
open Totatives (sg_lt sg_le)
open RationalPolynomialProductGaussianEmbedding (product product_lookup subst_product)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)
open RationalFiniteFubini (row column row_sum_at column_sum_at)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem two_row (P A B L N k i : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row twoMatrix i (succ N) (twoData P A B L k) ≐
      RationalPolynomialProductGaussianEmbedding.contribution A (product P B L N) (L+N) k i := by
  ipra_cases (lt_or_le k i) as [late,hi] with [hk]
  · refine Prf.eqTrans ?_ (contribution_outside _ _ _ _ _ late).eqSymm
    refine TerminalJetChain.sum_of_zero _ _ _ ?_
    ipra_enter [_hj] with [late] using [subst_scalarZero,subst_pairT,subst_twoData]
    rw [← row_body_at]
    refine (row_entry _ _ _ _).eqTrans ((two_cell_at _ _ _ _ _ _ _).eqTrans ?_)
    unfold twoCell
    exact (multiply_congr (.eqRefl _) ((multiply_congr (.eqRefl _) (jump_back _ _ _ _
      (lt_of_lt_of_le late (le_add_right _ _)))).eqTrans (multiply_zero_right _))).eqTrans (multiply_zero_right _)
  have hn := le_trans (Common.monus_le_self k i) hk
  have hl := le_trans hn (le_add_left N L)
  refine Prf.eqTrans ?_ ((contribution_inside _ _ _ _ _ hi).eqTrans (multiply_congr (.eqRefl _)
    ((padded_inside _ _ _ (Common.lt_succ_of_le hl)).eqTrans
      ((product_lookup _ _ _ _ _ hl).eqTrans (coefficient_low_flip _ _ _ _ _ hn))))).eqSymm
  refine Prf.eqTrans ?_ (RationalSumLinearity.sum_homogeneous contributionBody (succ N) (entry A i) (data B P L (monus k i)))
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [hi] using [subst_pairT,subst_twoData,subst_entry,subst_data]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((two_cell_at _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (RationalSumLinearity.scaled_term _ _ _ _).eqSymm
  unfold twoCell
  refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_
    ((contribution_body_at _ _ _ _ _).eqTrans (contribution_jump _ _ _ _ _)).eqSymm)
  exact multiply_congr (.eqRefl _) (jump_twice _ _ _ _ _ hi)

#print axioms two_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
