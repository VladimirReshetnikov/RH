import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalSupport

/-! A point outside the support cannot enter it under
conjugation. Otherwise conjugating its recovered block
back gives an address for the original point. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

theorem undo_affine (p N s D y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] belongs p N s D) :
    Γ ⊢[PRAAx] ChainList.transform p N s D (affine p N s y) ≐
      affine p N s (ChainList.transform p N s D y) := by
  let B := reciprocal p N s D
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have b := inverse_belongs _ _ _ _ f h
  have e : Γ ⊢[PRAAx] D ≐ reciprocal p N s B :=
    cancel_left p N s B _ _ hp hn b.andE₂ h.andE₁ (reciprocal_lt _ _ _ _ hp hn)
      ((left_inverse _ _ _ _ hp hn h.andE₁ h.andE₂).eqTrans (right_inverse _ _ _ _ hp hn b.andE₂).eqSymm)
  exact (change_congr _ _ _ (.eqRefl B) e (.eqRefl _)).eqTrans
    ((affine_change p N s B y f b).eqTrans
      (add_congr _ _ _ (.eqRefl _) (change_congr _ _ _ (.eqRefl B) e.eqSymm (.eqRefl _))))

theorem off_support (p r k s a x y : PTm n) (f : Γ ⊢[PRAAx] field p (dimension r k))
    (ha : Γ ⊢[PRAAx] isUnit p a) (hx : Γ ⊢[PRAAx] belongs p (dimension r k) s x)
    (e : Γ ⊢[PRAAx] y ≐ forward p (dimension r k) s (diagonal p (dimension r k) s r k a) x)
    (off : Γ ⊢[PRAAx] le (pw p (upper r k*s)) (slot p r k s x)) :
    Γ ⊢[PRAAx] le (pw p (upper r k*s)) (slot p r k s y) := by
  ipra_cases (lt_or_le (slot p r k s y) (pw p (upper r k*s))) as [hit,miss] with [f,ha,hx,e,off]
  · let N := dimension r k
    let D := diagonal p N s r k a
    let B := reciprocal p N s D
    let u := slot p r k s y
    let Y := block p r k s u
    have hp := f.andE₁
    have hn := f.andE₂.andE₁
    have h := diag_belongs p N s r k a f ha
    have inv := left_inverse p N s D hp hn h.andE₁ h.andE₂
    have t := (at_slot _ _ _ _ _ hit).eqTrans e
    have b := (change_congr p N s (.eqRefl B) (.eqRefl D) t).eqTrans
      (cancel_pair p N s B D D B x f hx inv inv)
    have c := b.eqSymm.eqTrans (undo_affine p N s D Y f h)
    have l := backward_link p N s r k a Y f ha (layout_lt _ _ _ _ _ _ hp hn)
    have z := read_slot p r k s a u (ChainList.transform p N s D Y) x f ha hit
      (product_lt _ _ _ _ _ hp hn) (.orI₂ l) c
    exact lt_irrefl _ _ (le_trans z.andE₁ off)
  · exact miss

#print axioms undo_affine
#print axioms off_support

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
