import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitMatrixView

/-! Compute a product of readers with matching inner coordinates.
When the summation variable runs in chain order, reindex by
the block permutation before reading the product word. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem inner_sum (f g : PTm 2) (b : Bool) (r k x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (dimension (Syn.shift r) (Syn.shift k)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        inst2 g (address b (Syn.shift r) (Syn.shift k) (var 0)) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (dimension r k) x ≐ ap2 (sumF g) (dimension r k) y := by
  cases b
  · refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_dimension]
    exact h.allOpen.wk.impE hi
  · refine Prf.eqTrans ?_ (block_sum g r k y)
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_dimension]
    exact (h.allOpen.wk.impE hi).eqTrans (reordered_at _ _ _ _ _).eqSymm

theorem view_product (A B : PTm 3) (a b c : Bool) (p r k s l x y u v i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] view A a b p r k l x u)
    (hb : Γ ⊢[PRAAx] view B b c p r k l y v)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    let N := dimension r k
    Γ ⊢[PRAAx] rem (dot (rowB A) (colB B) N (pairT i x) (pairT j y)) p ≐
      cell p N (product p N s u v) l (address a r k i) (address c r k j) := by
  intro N
  refine Prf.eqTrans ?_ (product_cell _ _ _ _ _ _ _ _ hp hl (address_lt a r k i hi)
    (address_lt c r k j hj)).eqSymm
  refine congrAp2 remF ?_ (.eqRefl _)
  unfold dot rowValue N
  refine inner_sum _ _ b r k _ _ ?_
  ipra_enter [ht] with [hp,hi,hj,ha,hb] using [subst_dimension,subst_address,subst_view,
    subst_rowData,subst_column]
  have mid := address_lt b _ _ _ ht
  have left := view_at _ _ _ _ _ _ _ _ _ _ _ ha hi ht
  have right := view_at _ _ _ _ _ _ _ _ _ _ _ hb ht hj
  ipra_rw [mixed_at,row_at,col_at,left,right,factor_at,column_digit _ _ _ _ _ _ hp mid]
    using [subst_inst2,subst_inst3,subst_cell,subst_digit,subst_column]

#print axioms inner_sum
#print axioms view_product

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
