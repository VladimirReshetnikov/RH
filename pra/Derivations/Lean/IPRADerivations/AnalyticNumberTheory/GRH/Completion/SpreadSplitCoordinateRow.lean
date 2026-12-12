import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCoordinate

/-! The endpoint covector acts on an arbitrary column by the
last row of the corresponding matrix product. For the pair
reference the product is the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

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

theorem endpoint_product (p r k s d l v a m j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    let z := key p r k s d l v
    let N := dimension r k
    Γ ⊢[PRAAx] rem (dot (rows coordTable) (colB entries) N (pairT a z)
      (pairT j (SpreadKrylov.args p N m l))) p ≐
      cell p N (product p N s (inverseAt p N s z a) m) l (toBlock r k (r+r)) j := by
  intro z N
  have hi : Γ ⊢[PRAAx] lt (r+r) (dimension r k) := by ipra_le! using [dimension]
  refine Prf.eqTrans ?_ (product_cell _ _ _ _ _ _ _ _ hp hl (to_block r k _ hi).andE₁ hj).eqSymm
  refine congrAp2 remF ?_ (.eqRefl _)
  unfold N z dot rowValue
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hx] with [hp] using [subst_dimension,subst_key,subst_args,subst_inverseAt,subst_toBlock,
    subst_rowData,subst_column]
  ipra_rw [mixed_at,coord_row,col_at,entries_at,factor_at,column_digit _ _ _ _ _ _ hp hx]
    using [subst_inst2,subst_inst3,subst_coordinate,subst_cell,subst_digit,subst_column]

theorem endpoint_cell (p r k s d l v a b j : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (hb : Γ ⊢[PRAAx] lt b (lengthAt (pairT l (query p r k s d))))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    let z := key p r k s d l v
    let N := dimension r k
    let g := basis p N s z b
    (Γ ⊢[PRAAx] equalMod (rows coordTable) p N (pairT b z) (pairT a z)) →
    (Γ ⊢[PRAAx] cell p N (relative p N s (basis p N s z a) g) l (toBlock r k (r+r)) j ≐
      eqb (toBlock r k (r+r)) j) := by
  intro z N g same
  have hp := f.andE₁
  have ok := basis_valid p r k s d l v b f hb
  have eq := SpreadKrylov.pairing _ (colB entries) _ _ _ _
    (pairT j (SpreadKrylov.args p N g l)) hp same
  have e := (endpoint_product p r k s d l v a g j hp hl hj).eqSymm.eqTrans
    (eq.eqSymm.eqTrans (endpoint_product p r k s d l v b g j hp hl hj))
  have inv := left_inverse p N s g hp f.andE₂.andE₁ ok.andE₁ ok.andE₂
  have h : Γ ⊢[PRAAx] lt (r+r) (dimension r k) := by ipra_le! using [dimension]
  refine e.eqTrans ?_
  change Γ ⊢[PRAAx] cell p N (product p N s (reciprocal p N s g) g) l _ j ≐ _
  ipra_rw [inv] using [subst_cell]
  exact identity_cell _ _ _ _ _ _ hp hl (to_block r k _ h).andE₁ hj

#print axioms endpoint_product
#print axioms endpoint_cell

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
