import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedRow

/-! Commuting successive rational convolutions on the original
coefficient arrays, by transposing the finite array of increments. -/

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

theorem swap_increments (P A B L N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] coefficient A (product P B L N) (L+N) (succ N) k ≐
      coefficient B (product P A L N) (L+N) (succ N) k := by
  refine Prf.eqTrans ?_ ((RationalFiniteFubini.fubini twoMatrix (succ N) (succ N)
    (twoData P A B L k)).eqTrans ?_)
  · refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
    ipra_enter [_hi] with [hk] using [subst_data,subst_product,subst_pairT,subst_twoData]
    exact (contribution_body_at _ _ _ _ _).eqTrans
      ((row_sum_at _ _ _ _).eqTrans (two_row _ _ _ _ _ _ _ hk)).eqSymm
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [hk] using [subst_data,subst_product,subst_pairT,subst_twoData]
  ipra_scope j sh Δ shifting [P,A,B,L,N,k]
  refine (column_sum_at _ _ _ _).eqTrans (Prf.eqTrans ?_ ((two_row P' B' A' L' N' k' j hk).eqTrans
    (contribution_body_at _ _ _ _ _).eqSymm))
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_twoData]
  rw [← row_body_at,← column_body_at]
  exact (column_entry _ _ _ _).eqTrans ((two_cell_at _ _ _ _ _ _ _).eqTrans
    ((two_cell_swap _ _ _ _ _ _ _).eqTrans ((row_entry _ _ _ _).eqTrans (two_cell_at _ _ _ _ _ _ _)).eqSymm))

#print axioms swap_increments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
