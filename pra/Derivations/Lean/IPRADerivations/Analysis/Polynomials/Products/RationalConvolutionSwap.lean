import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionWindow

/-! # Interchanging two successive factors below the truncation degree -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalEulerProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalDivision (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at
  contribution_inside contribution_outside product product_lookup subst_product contributionBody)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open GaussianRationalPolynomialProduct (data subst_data)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalFiniteFubini (row column row_sum_at column_sum_at)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jump_twice (P L k i j : PTm n) (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] jumpValue P L (i+j) k ≐ jumpValue P L j (monus k i) := by
  have h := (eq_add_of_le hi).eqTrans (add_comm _ _)
  unfold jumpValue
  have e : Γ ⊢[PRAAx] monus (i+j) k ≐ monus j (monus k i) :=
    (congrMonus (add_comm _ _) h).eqTrans (monus_add_add _ _ _)
  have d : Γ ⊢[PRAAx] monus k (i+j) ≐ monus (monus k i) j :=
    (congrMonus h (add_comm _ _)).eqTrans (monus_add_add _ _ _)
  ipra_rw [e,d] using [RationalArithmetic.subst_select,subst_padded]

def twoData (P A B L k : PTm n) := pairT (pairT P L) (pairT (pairT A B) k)
ipra_subst twoData

def twoCell (P A B L k i j : PTm n) :=
  multiply (entry A i) (multiply (entry B j) (jumpValue P L (i+j) k))
ipra_subst twoCell

def twoMatrix : PTm 3 :=
  let x := fstT (var 2)
  let y := fstT (sndT (var 2))
  twoCell (fstT x) (fstT y) (sndT y) (sndT x) (sndT (sndT (var 2))) (var 0) (var 1)

theorem two_cell_at (P A B L k i j : PTm n) :
    Γ ⊢[PRAAx] inst3 twoMatrix i j (twoData P A B L k) ≐ twoCell P A B L k i j := by
  ipra_eval [twoMatrix,twoData,subst_twoCell]

theorem two_cell_swap (P A B L k i j : PTm n) :
    Γ ⊢[PRAAx] twoCell P A B L k i j ≐ twoCell P B A L k j i := by
  unfold twoCell
  ipra_rw [add_comm i j] using [subst_multiply,subst_jumpValue]
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

#print axioms jump_twice
#print axioms two_cell_at
#print axioms two_cell_swap

theorem two_row (P A B L N k i : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row twoMatrix i (succ N) (twoData P A B L k) ≐
      RationalPolynomialProductGaussianEmbedding.contribution A (product P B L N) (L+N) k i := by
  ipra_cases (lt_or_le k i) as [late,hi] with [hk]
  · refine Prf.eqTrans ?_ (contribution_outside _ _ _ _ _ late).eqSymm
    refine RationalSumZero.sum_of_zero _ _ _ ?_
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
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [hi] using [subst_pairT,subst_twoData,subst_entry,subst_data]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((two_cell_at _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (RationalSumLinearity.scaled_term _ _ _ _).eqSymm
  unfold twoCell
  refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_
    ((contribution_body_at _ _ _ _ _).eqTrans (contribution_jump _ _ _ _ _)).eqSymm)
  exact multiply_congr (.eqRefl _) (jump_twice _ _ _ _ _ hi)

#print axioms two_row

theorem swap_increments (P A B L N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] coefficient A (product P B L N) (L+N) (succ N) k ≐
      coefficient B (product P A L N) (L+N) (succ N) k := by
  refine Prf.eqTrans ?_ ((RationalFiniteFubini.fubini twoMatrix (succ N) (succ N)
    (twoData P A B L k)).eqTrans ?_)
  · refine RationalKernel.sum_eq _ _ _ _ _ ?_
    ipra_enter [_hi] with [hk] using [subst_data,subst_product,subst_pairT,subst_twoData]
    exact (contribution_body_at _ _ _ _ _).eqTrans
      ((row_sum_at _ _ _ _).eqTrans (two_row _ _ _ _ _ _ _ hk)).eqSymm
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [hk] using [subst_data,subst_product,subst_pairT,subst_twoData]
  ipra_scope j sh Δ shifting [P,A,B,L,N,k]
  refine (column_sum_at _ _ _ _).eqTrans (Prf.eqTrans ?_ ((two_row P' B' A' L' N' k' j hk).eqTrans
    (contribution_body_at _ _ _ _ _).eqSymm))
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_twoData]
  rw [← row_body_at,← column_body_at]
  exact (column_entry _ _ _ _).eqTrans ((two_cell_at _ _ _ _ _ _ _).eqTrans
    ((two_cell_swap _ _ _ _ _ _ _).eqTrans ((row_entry _ _ _ _).eqTrans (two_cell_at _ _ _ _ _ _ _)).eqSymm))

#print axioms swap_increments

end LeanProofs.IPRA.Analysis.RationalEulerProduct
