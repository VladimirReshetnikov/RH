import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathPolynomial

/-! Expand the product of raw columns by one simultaneous choice of
summand per column. This works for nonstandard row and column counts. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
open RationalFiniteFubini (subst_row)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def atomSums (f K : PTm 3) (d x h L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    inst3 f (Syn.shift d) (var 0) (Syn.shift x) ≐
      RationalFiniteFubini.row K (var 0) (Syn.shift L) (pairT (Syn.shift d) (Syn.shift x)))
ipra_subst atomSums [Syn.subst_shift,Syn.shift_subst,subst_row]

theorem atom_sums_product (f K : PTm 3) (d x h L : PTm n)
    (sums : Γ ⊢[PRAAx] atomSums f K d x h L) :
    Γ ⊢[PRAAx] pathBlock f x d h ≐ pickSum K L h (pairT d x) := by
  ipra_induct_upto h using [subst_pathBlock,subst_pickSum,subst_pairT]
  · exact (product_zero _ _).eqTrans (pick_sum_empty _ _ _).eqSymm
  · ipra_step [ih,hj] with [sums] using [subst_pathBlock,subst_pickSum,subst_pairT,subst_atomSums]
    refine (path_block_next _ _ _ _).eqTrans
      ((multiply_congr ih ?_).eqTrans (pick_sum_next _ _ _ _).eqSymm)
    ipra_elim sums at (var 0) with [hj] using [atomSums,subst_inst3,subst_row,subst_pairT]

#print axioms atom_sums_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
