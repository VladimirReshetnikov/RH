import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSourceView

/-! The coordinate and relative matrices computed from the
accepted group representatives implement both changes of
basis at the place of the list. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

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
open SpreadKrylov (composes intertwines rowEq subst_composes subst_intertwines subst_rowEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem coord_action (p r k s d l v a : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] lt a (lengthAt (pairT l (query p r k s d)))) :
    let z := key p r k s d l v
    Γ ⊢[PRAAx] intertwines coordTable dualTable (chainTable (reader owner))
      p (dimension r k) z (pairT a z) :=
  view_intertwines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f.andE₁ hl
    (coord_view p r k s d l v a) (dual_view p r k s d l v) (chain_view p r k s d l v a)
    (transform_action _ _ _ _ _ f (basis_valid p r k s d l v a f ha))

theorem turn_action (V : PTm 2) (p r k s d l a : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (hl : Γ ⊢[PRAAx] lt l s)
    (ha : Γ ⊢[PRAAx] lt a (lengthAt (pairT l (query p r k s d)))) :
    let t := pairT l (query p r k s d)
    let N := dimension r k
    let z := placeKey V p N (r+r) t a
    let b := refIndex V coordTable p N z a
    let R := turnTable V coordTable
    let Y := chainTable (reader owner)
    Γ ⊢[PRAAx] intertwines R Y Y p N (pairT b z) (pairT a z) ⋏
      composes R coordTable p N (pairT b z) (pairT a z) := by
  intro t N z b R Y
  let v := firstWord V p N t a
  have pass := basis_valid p r k s d l v a f ha
  have hb := (pair_spec V coordTable p N (r+r) t a f.andE₁ ha).andE₁
  have ref := basis_valid p r k s d l v b f hb
  have change := turn_view (Γ := Γ) V coordTable p r k s d l v a
  refine .andI ?_ ?_
  · exact view_intertwines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f.andE₁ hl change
      (chain_view p r k s d l v b) (chain_view p r k s d l v a)
      (relative_action _ _ _ _ _ _ f pass ref)
  · exact view_composes _ _ _ _ _ _ _ _ _ _ _ _ f.andE₁ hl change
      (coord_view p r k s d l v a) (coord_view p r k s d l v b)
      (undo_right _ _ _ _ _ f ref (inverse_belongs _ _ _ _ f pass).andE₁)

#print axioms coord_action
#print axioms turn_action

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
