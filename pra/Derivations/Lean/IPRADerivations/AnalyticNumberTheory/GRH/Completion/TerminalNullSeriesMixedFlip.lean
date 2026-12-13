import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedPad

/-! Reflect a low coefficient of the actual convolution. The degree
bound is required only on the second input. -/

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
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_low_flip (P A L N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] coefficient P A N (succ L) k ≐ coefficient A P L (succ N) k := by
  let f := paddedBody contributionBody
  let x := pairT (succ L) (data P A N k)
  refine (coefficient_window _ _ _ _ _).eqTrans ((RationalSumReversal.reverse f (succ k) x).eqSymm.eqTrans ?_)
  refine Prf.eqTrans ?_ (coefficient_clip _ _ _ _ _ (Common.succ_le_succ hk)).eqSymm
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  unfold x f
  ipra_enter [hi] with [hk] using [subst_pairT,subst_data,GaussianRationalFiniteSumReversal.subst_data]
  ipra_scope i sh Δ shifting [P,A,L,N,k]
  have low := Common.le_of_lt_succ hi
  refine (GaussianRationalFiniteSumReversal.reverse_body_at _ _ _ _).eqTrans
    ((congrInst2 _ (succ_monus_succ _ _) (.eqRefl _)).eqTrans ?_)
  refine (window_cell _ _ _ _ _ _ (Common.monus_le_self _ _) hk).eqTrans ?_
  refine (multiply_commutative _ _).eqTrans ?_
  exact (multiply_congr (entry_congr (.eqRefl _) (Common.monus_monus_of_le low)) (.eqRefl _)).eqTrans
    ((contribution_body_at _ _ _ _ _).eqTrans (contribution_inside _ _ _ _ _ low)).eqSymm

#print axioms coefficient_low_flip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
