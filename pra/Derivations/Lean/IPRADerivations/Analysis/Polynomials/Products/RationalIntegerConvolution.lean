import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsRemainderInteger
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsProductDecomposition
import IPRADerivations.Core.LogicTactics

/-! # Integrality of bivariate convolutions and monic product remainders -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalSupMetric (denominatorOf)
open GaussianPolynomialMonicCompanion (rowShape)
open CyclotomicRowsIntegerScalars (integerEntries integer_entry_at entries_congr denominator_congr
  integer_add product_integer)
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at zeros_integer)
open CyclotomicRowsProductDecomposition (productRows product_shape product_rows_length)
open RationalMonicSplitProduct (productRemainder)
open RationalBivariatePolynomialProductGaussianEmbedding
  (paddedRow padded_row_inside padded_row_outside contribution contribution_inside contribution_outside
   rowSum row_sum_zero row_sum_succ product product_lookup)
open RationalPolynomialBuffersGaussianEmbedding (added_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pad (B q b i : PTm n) (h : Γ ⊢[PRAAx] integerRows B (succ q) b) :
    Γ ⊢[PRAAx] integerEntries (paddedRow B q b i) (succ b) := by
  ipra_rcases lt_or_le i (succ q) as hi | hi with [h]
  · exact entries_congr (padded_row_inside _ _ _ _ hi).eqSymm (.eqRefl _) (integer_row_at _ _ _ _ h hi)
  · exact entries_congr (padded_row_outside _ _ _ _ hi).eqSymm (.eqRefl _) (zeros_integer _)

theorem summand (A B p q a b k i : PTm n)
    (hA : Γ ⊢[PRAAx] integerRows A (succ p) a) (hB : Γ ⊢[PRAAx] integerRows B (succ q) b)
    (hi : Γ ⊢[PRAAx] lt i (succ p)) :
    Γ ⊢[PRAAx] integerEntries (contribution A B q a b k i) (succ (a+b)) := by
  ipra_rcases lt_or_le k i as lt | le with [hA,hB,hi]
  · exact entries_congr (contribution_outside _ _ _ _ _ _ _ lt).eqSymm (.eqRefl _) (zeros_integer _)
  refine entries_congr (contribution_inside _ _ _ _ _ _ _ le).eqSymm (.eqRefl _) ?_
  have left := integer_row_at _ _ _ _ hA hi
  have right := pad B q b (monus k i) hB
  ipra_enter [hs] with [left,right]
  exact product_integer _ _ _ _ _ left right (Order.le_of_lt_succ hs)

theorem partial_row (A B p q a b k t s : PTm n)
    (hA : Γ ⊢[PRAAx] integerRows A (succ p) a) (hB : Γ ⊢[PRAAx] integerRows B (succ q) b)
    (ht : Γ ⊢[PRAAx] le t (succ p)) (hs : Γ ⊢[PRAAx] lt s (succ (a+b))) :
    Γ ⊢[PRAAx] denominatorOf (entry (rowSum A B q a b k t) s) ≐ one := by
  ipra_induct_upto t
  · exact integer_entry_at _ _ _ (entries_congr (row_sum_zero _ _ _ _ _ _).eqSymm (.eqRefl _)
      (zeros_integer _)) hs
  · ipra_step [ih,hlt] with [hA,hB,ht,hs]
    have next := summand _ _ _ _ _ _ (Syn.shift k) _ hA hB (le_trans hlt ht)
    exact (denominator_congr ((entry_congr (row_sum_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (added_lookup _ _ _ _ hs))).eqTrans (integer_add _ _ ih (integer_entry_at _ _ _ next hs))

theorem integer_convolution (A B p q a b : PTm n)
    (hA : Γ ⊢[PRAAx] integerRows A (succ p) a) (hB : Γ ⊢[PRAAx] integerRows B (succ q) b) :
    Γ ⊢[PRAAx] integerRows (product A B p q a b) (succ (p+q)) (a+b) := by
  unfold integerRows integerEntries
  ipra_enter [hk,hs] with [hA,hB]
  exact (denominator_congr (entry_congr (product_lookup _ _ _ _ _ _ _ (Order.le_of_lt_succ hk))
    (.eqRefl _))).eqTrans (partial_row _ _ _ _ _ _ _ _ _ hA hB (le_refl _) hs)

theorem integral_reduction (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (sh : Γ ⊢[PRAAx] rowShape F m zero)
    (f : Γ ⊢[PRAAx] integerRows F m zero)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] integerRows (productRemainder F G H m) m zero := by
  have e := Common.pos_of_one_le hm
  have rows := integer_convolution G H _ _ zero zero (change_count e g) (change_count e h)
  exact CyclotomicRowsRemainderInteger.remainder_integer F (productRows G H m) m (pred m+pred m)
    (.andI hm (.andI len (.andI sh (.andI (product_rows_length _ _ _) (product_shape _ _ _)))))
    f (CyclotomicRowsIntegerCompanion.rows_congr (.eqRefl _) (add_zero zero) rows)

#print axioms integer_convolution
#print axioms integral_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
