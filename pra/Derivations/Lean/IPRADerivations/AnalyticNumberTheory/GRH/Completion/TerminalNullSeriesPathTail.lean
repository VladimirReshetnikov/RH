import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathHead

/-! The rest of a row contributes only unit factors up to its last
entry. The complete row therefore reproduces the coupling weight times
the unpadded gamma product. -/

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

theorem jump_row_tail (f : PTm 3) (x j A R w K k b L t : PTm n)
    (read : Γ ⊢[PRAAx] jumpRow f x j A R w K k b L)
    (ht : Γ ⊢[PRAAx] le (K+t) L) :
    Γ ⊢[PRAAx] pathBlock f x j (K+t) ≐ routeProduct A R w K k K := by
  ipra_induct_upto t using [subst_pathBlock,subst_routeProduct]
  · ipra_rw [add_zero] using [subst_pathBlock]
    exact jump_row_head _ _ _ _ _ _ _ _ _ _ _ read (le_trans (le_add_right _ _) ht) (le_refl _)
  · ipra_step [ih,hi] with [read,ht] using [subst_pathBlock,subst_routeProduct,subst_jumpRow]
    ipra_scope h sh Δ shifting [K,L]
    have hl : Δ ⊢[PRAAx] lt (K'+h) L' :=
      le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hi)) ht
    ipra_rw [add_succ] using [subst_pathBlock]
    refine (jump_row_next _ _ _ _ _ _ _ _ _ _ _ read).eqTrans ?_
    exact (multiply_congr ih (jump_factor_pad _ _ _ _ _ _ _ _ (le_add_right _ _) hl)).eqTrans
      (multiply_one_right _ (route_product_form _ _ _))

theorem jump_row_full (f : PTm 3) (x j A R w K k b L : PTm n)
    (read : Γ ⊢[PRAAx] jumpRow f x j A R w K k b L)
    (hl : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] pathBlock f x j (succ L) ≐ multiply b (routeProduct A R w K k K) := by
  have head : Γ ⊢[PRAAx] pathBlock f x j L ≐ routeProduct A R w K k K := by
    have e := eq_add_of_le hl
    ipra_rw [e] using [subst_pathBlock]
    exact jump_row_tail _ _ _ _ _ _ _ _ _ _ _ read (le_congr e (.eqRefl _) (le_refl _))
  exact (jump_row_next _ _ _ _ _ _ _ _ _ _ _ read).eqTrans
    ((multiply_congr head (jump_factor_weight _ _ _ _ _ _ _)).eqTrans (multiply_commutative _ _))

#print axioms jump_row_tail
#print axioms jump_row_full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
