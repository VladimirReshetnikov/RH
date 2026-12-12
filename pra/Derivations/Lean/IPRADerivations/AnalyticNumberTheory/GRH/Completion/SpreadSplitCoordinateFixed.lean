import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCoordinateRow

/-! Relative to the basis with matching endpoints, the last
row is the corresponding unit row. Converting both indices
to block order preserves the distinction of the off-diagonal cells. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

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

theorem block_ne (r k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (off : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] neg (toBlock r k i ≐ toBlock r k j) := by
  refine .impI (off.wk.impE ?_)
  refine (to_block r k i hi).andE₂.wk.eqSymm.eqTrans (Prf.eqTrans ?_ (to_block r k j hj).andE₂.wk)
  have h : (toBlock r k i ≐ toBlock r k j)::Γ ⊢[PRAAx] toBlock r k i ≐ toBlock r k j := .hyp0
  ipra_rw [h] using [subst_fromBlock]

theorem fixes (V : PTm 2) (p r k s d l a : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] lt a (lengthAt (pairT l (query p r k s d)))) :
    let t := pairT l (query p r k s d)
    let N := dimension r k
    let z := placeKey V p N (r+r) t a
    Γ ⊢[PRAAx] fixedLast (turnTable V coordTable) p N (r+r) (pairT a z) := by
  dsimp only [fixedLast]
  ipra_enter [hj,off] with [f,hl,ha] using [subst_field,subst_dimension,subst_lengthAt,subst_query,
    subst_inst3,subst_placeKey,neg]
  ipra_scope j sh Δ shifting [p,r,k,s,d,l,a]
  let N := dimension r' k'
  let L := r'+r'
  let t := pairT l' (query p' r' k' s' d')
  let v := firstWord V p' N t a'
  have hL : Δ ⊢[PRAAx] lt L N := by ipra_le! using [L,N,dimension]
  have ref := pair_spec V coordTable p' N L t a' f.andE₁ ha
  have e := endpoint_cell p' r' k' s' d' l' v a' _ (toBlock r' k' j) f hl ref.andE₁
    (to_block _ _ _ hj).andE₁ ref.andE₂.andE₂
  have m := (turn_entry (Γ := Δ) V coordTable p' r' k' s' d' l' v a' L j).eqTrans
    (e.eqTrans (eqb_of_ne (block_ne _ _ _ _ hL hj off)))
  exact (congrAp2 remF m (.eqRefl _)).eqTrans (rem_zero _)

#print axioms block_ne
#print axioms fixes

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
