import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalBlock

/-! The support consists of the affine translates of the block
layout. Transport the actual support code in both directions
by reading back the conjugate of its strictly upper part. -/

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

def slot (p r k s x : PTm n) :=
  locate blockDigits blockReader p (dimension r k) s (upper r k*s) (blockParams r k s) x

ipra_subst slot

theorem at_slot (p r k s x : PTm n) (h : Γ ⊢[PRAAx] lt (slot p r k s x) (pw p (upper r k*s))) :
    Γ ⊢[PRAAx] affine p (dimension r k) s (block p r k s (slot p r k s x)) ≐ x :=
  image_locate _ _ _ _ _ _ _ _ h

theorem read_slot (p r k s a u v y : PTm n) (f : Γ ⊢[PRAAx] field p (dimension r k))
    (ha : Γ ⊢[PRAAx] isUnit p a) (hu : Γ ⊢[PRAAx] lt u (pw p (upper r k*s)))
    (hv : Γ ⊢[PRAAx] lt v (volume p (dimension r k) s))
    (h : Γ ⊢[PRAAx] adjacent p (dimension r k) s r k a (block p r k s u) v)
    (e : Γ ⊢[PRAAx] y ≐ affine p (dimension r k) s v) :
    Γ ⊢[PRAAx] lt (slot p r k s y) (pw p (upper r k*s)) ⋏
      block p r k s (slot p r k s y) ≐ v := by
  have b := restore_block _ _ _ _ _ _ _ f ha hu hv h
  have low : Γ ⊢[PRAAx] lt (read p r k s v) (pw p (upper r k*s)) := SpreadKrylov.below _ _ _ _ f.andE₁
  have c : Γ ⊢[PRAAx] slot p r k s y ≐ read p r k s v := by
    have t := e.eqTrans (add_congr _ _ _ (.eqRefl _) b.eqSymm)
    ipra_rw [t] using [subst_slot]
    exact locate_image _ _ _ _ _ _ _ _ f.andE₁ (block_addresses _ _ _) low
  ipra_rw [c] using [subst_block]
  exact .andI low b

theorem on_support (p r k s a x y : PTm n) (f : Γ ⊢[PRAAx] field p (dimension r k))
    (ha : Γ ⊢[PRAAx] isUnit p a)
    (e : Γ ⊢[PRAAx] y ≐ forward p (dimension r k) s (diagonal p (dimension r k) s r k a) x)
    (hx : Γ ⊢[PRAAx] lt (slot p r k s x) (pw p (upper r k*s))) :
    Γ ⊢[PRAAx] lt (slot p r k s y) (pw p (upper r k*s)) ⋏
      linked p (dimension r k) s r k a (block p r k s (slot p r k s x))
        (block p r k s (slot p r k s y)) := by
  let N := dimension r k
  let D := diagonal p N s r k a
  let u := slot p r k s x
  let X := block p r k s u
  have l := forward_link p N s r k a X f ha
  have c := e.eqTrans ((change_congr _ _ _ (.eqRefl _) (.eqRefl _) (at_slot _ _ _ _ _ hx).eqSymm).eqTrans
    (affine_change p N s D X f (diag_belongs _ _ _ _ _ _ f ha)))
  have b := read_slot p r k s a u (forward p N s D X) y f ha hx
    (product_lt _ _ _ _ _ f.andE₁ f.andE₂.andE₁) (.orI₁ l) c
  exact .andI b.andE₁ (l.eqTrans (product_congr p N s b.andE₂.eqSymm (.eqRefl D)))

#print axioms read_slot
#print axioms on_support

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
