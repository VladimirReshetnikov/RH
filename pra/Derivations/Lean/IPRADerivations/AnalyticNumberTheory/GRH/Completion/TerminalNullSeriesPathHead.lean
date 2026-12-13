import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathGrid

/-! The first K positions of a row reproduce every prefix of the
inner path product in its original order. -/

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
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalArithmetic (multiply_guard)
open RationalSumConstants (multiply_one_right)
open RationalAlgebra (multiply_associative multiply_commutative)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open GaussianRationalFubini (rowBody row_entry)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def jumpRow (f : PTm 3) (x j A R w K k b L : PTm n) :=
  Fm.all (inst3 f (Syn.shift j) (var 0) (Syn.shift x) ≐ jumpFactor
    (Syn.shift A) (Syn.shift R) (Syn.shift w) (Syn.shift K) (Syn.shift k) (Syn.shift b)
    (Syn.shift L) (var 0))
ipra_subst jumpRow [Syn.subst_shift,Syn.shift_subst]

theorem jump_row_next (f : PTm 3) (x j A R w K k b L h : PTm n)
    (read : Γ ⊢[PRAAx] jumpRow f x j A R w K k b L) :
    Γ ⊢[PRAAx] pathBlock f x j (succ h) ≐
      multiply (pathBlock f x j h) (jumpFactor A R w K k b L h) := by
  refine (path_block_next _ _ _ _).eqTrans (multiply_congr (.eqRefl _) ?_)
  ipra_simpa_inst [Fm.subst_eq,subst_inst3,subst_jumpFactor] using read.allE h

theorem jump_row_head (f : PTm 3) (x j A R w K k b L h : PTm n)
    (read : Γ ⊢[PRAAx] jumpRow f x j A R w K k b L)
    (hl : Γ ⊢[PRAAx] le K L) (hh : Γ ⊢[PRAAx] le h K) :
    Γ ⊢[PRAAx] pathBlock f x j h ≐ routeProduct A R w K k h := by
  ipra_induct_upto h using [subst_pathBlock,subst_routeProduct]
  · exact (product_zero _ _).eqTrans (product_zero _ _).eqSymm
  · ipra_step [ih,hi] with [read,hl,hh] using [subst_pathBlock,subst_routeProduct,subst_jumpRow]
    exact (jump_row_next _ _ _ _ _ _ _ _ _ _ _ read).eqTrans
      ((multiply_congr ih (jump_factor_live _ _ _ _ _ _ _ _ (le_trans hi hh) hl)).eqTrans
        (route_product_next _ _ _ _ _ _).eqSymm)

#print axioms jump_row_next
#print axioms jump_row_head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
