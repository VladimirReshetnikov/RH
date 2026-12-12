import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWalkFirst

/-! In the chosen basis the original first vector becomes
the first unit vector. The first coordinate is unchanged
by the switch between block and chain order. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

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
open SpreadKrylov (args read_word columns reverseRows starts lastDual subst_starts subst_lastDual
  subst_columns subst_reverseRows subst_firstWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem first_unit (r k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    Γ ⊢[PRAAx] eqb (toBlock r k i) zero ≐ eqb zero i := by
  have h : Γ ⊢[PRAAx] toBlock r k zero ≐ zero :=
    SpreadKrylov.cut_before _ _ (Common.one_le_succ _)
  ipra_cases (eq_or_ne i zero) as [e,off] with [h,hi]
  · ipra_rw [e,h] using [subst_toBlock]
  · have hz : Γ ⊢[PRAAx] lt zero (dimension r k) := by ipra_le! using [dimension]
    have miss := block_ne _ _ _ _ hi hz.wk off
    ipra_rw [h] at miss using [neg]
    exact (eqb_of_ne miss).eqTrans (eqb_of_ne (Order.ne_symm off)).eqSymm

theorem first_product (p r k s d l a i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    let t := pairT l (query p r k s d)
    let N := dimension r k
    let z := placeKey vectors p N (r+r) t a
    let g := basis p N s z a
    Γ ⊢[PRAAx] rem (dot (rowB coordTable) orbit N (pairT i (pairT a z)) (pairT zero z)) p ≐
      cell p N (product p N s (inverseAt p N s z a) g) l (toBlock r k i) zero := by
  intro t N z g
  have hz : Γ ⊢[PRAAx] lt zero N := by ipra_le! using [N,dimension]
  refine Prf.eqTrans ?_ (product_cell _ _ _ _ _ _ _ _ hp hl (to_block _ _ _ hi).andE₁ hz).eqSymm
  refine congrAp2 remF ?_ (.eqRefl _)
  unfold dot rowValue g z N t
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hp] using [subst_placeKey,subst_query,subst_dimension,subst_basis,
    subst_inverseAt,subst_column,subst_rowData,subst_toBlock]
  ipra_rw [mixed_at,row_at,orbit_entry _ _ _ _ _ _ _ _ hp hj,factor_at,column_digit _ _ _ _ _ _ hp hj]
    using [subst_inst2,subst_inst3,subst_cell,subst_digit,subst_column]
  exact congrMul (coord_entry _ _ _ _ _ _ _ _ _ _) (.eqRefl _)

theorem initial (p r k s d l a : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] lt a (lengthAt (pairT l (query p r k s d)))) :
    let t := pairT l (query p r k s d)
    let N := dimension r k
    let z := placeKey vectors p N (r+r) t a
    Γ ⊢[PRAAx] starts coordTable orbit p N z (pairT a z) := by
  intro t N z
  let g := basis p N s z a
  have h := basis_valid p r k s d l (firstWord vectors p N t a) a f ha
  have inv : Γ ⊢[PRAAx] product p N s (inverseAt p N s z a) g ≐ identity p N s :=
    left_inverse _ _ _ _ f.andE₁ f.andE₂.andE₁ h.andE₁ h.andE₂
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  unfold g z N t at inv
  unfold starts z N t
  ipra_enter [hi] with [hp,hn,hl,inv] using [subst_placeKey,subst_query,subst_dimension,subst_basis,
    subst_inverseAt,subst_product,subst_identity,subst_dot]
  ipra_rw [first_product _ _ _ _ _ _ _ _ hp hl hi,inv,identity_cell _ _ _ _ _ _ hp hl
    (to_block _ _ _ hi).andE₁ hn,first_unit _ _ _ hi] using [subst_cell]
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hp)
    (lt_of_le_of_lt (Common.eqb_le_one _ _) hp)).andE₂.eqSymm

#print axioms first_product
#print axioms initial

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
