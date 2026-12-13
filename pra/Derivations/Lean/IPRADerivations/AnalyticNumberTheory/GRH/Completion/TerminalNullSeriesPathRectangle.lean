import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathSamples

/-! Split a product over a rectangle at any point in the next row.
The common row length is arbitrary and can be nonstandard. -/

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

theorem route_product_form (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] wellFormed (product f i x) := by
  ipra_cases (zero_or_succ i) as [z,pos]
  · ipra_rw [z,product_zero] using [subst_product,subst_wellFormed]
    exact RationalNormalForm.normalize_well_formed _ _ (le_refl _)
  ipra_rw [pos,product_succ] using [subst_product,subst_wellFormed]
  exact multiply_guard _ _

def pathRectangle (f : PTm 3) (M x i : PTm n) :=
  product (rectangleBody f) i (pairT M x)
ipra_subst pathRectangle

def pathBlock (f : PTm 3) (x j t : PTm n) :=
  product (rowBody f) t (pairT j x)
ipra_subst pathBlock

theorem path_block_next (f : PTm 3) (x j t : PTm n) :
    Γ ⊢[PRAAx] pathBlock f x j (succ t) ≐ multiply (pathBlock f x j t) (inst3 f j t x) :=
  (product_succ _ _ _).eqTrans (multiply_congr (.eqRefl _) (row_entry _ _ _ _))

theorem path_rectangle_next (f : PTm 3) (M x j t : PTm n) (ht : Γ ⊢[PRAAx] lt t M) :
    Γ ⊢[PRAAx] pathRectangle f M x (j*M + succ t) ≐
      multiply (pathRectangle f M x (j*M + t)) (inst3 f j t x) := by
  have e := divide_unique M (j*M+t) j t (le_trans (Common.one_le_succ _) ht) (by ipra_ring) ht
  ipra_rw [add_succ] using [subst_pathRectangle]
  exact (product_succ _ _ _).eqTrans (multiply_congr (.eqRefl _)
    ((rectangle_body_at _ _ _ _).eqTrans (congrInst3 _ e.andE₁ e.andE₂ (.eqRefl _))))

theorem path_rectangle_prefix (f : PTm 3) (M x j t : PTm n) (ht : Γ ⊢[PRAAx] le t M) :
    Γ ⊢[PRAAx] pathRectangle f M x (j*M+t) ≐
      multiply (pathRectangle f M x (j*M)) (pathBlock f x j t) := by
  ipra_induct_upto t using [subst_pathRectangle,subst_multiply,subst_pathBlock]
  · ipra_rw [add_zero] using [subst_pathRectangle]
    exact (multiply_one_right _ (route_product_form _ _ _)).eqSymm.eqTrans
      (multiply_congr (.eqRefl _) (product_zero _ _).eqSymm)
  · ipra_step [ih,hi] with [ht] using [subst_pathRectangle,subst_multiply,subst_pathBlock]
    refine (path_rectangle_next _ _ _ _ _ (le_trans hi ht)).eqTrans
      ((multiply_congr ih (.eqRefl _)).eqTrans ((multiply_associative _ _ _).eqTrans ?_))
    exact multiply_congr (.eqRefl _) (path_block_next _ _ _ _).eqSymm

#print axioms route_product_form
#print axioms path_block_next
#print axioms path_rectangle_next
#print axioms path_rectangle_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
