import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalRank

/-! For a conjugate Y of X, keep only the identity DX = YD.
It determines each entry up to a unit and works in both
directions without evaluating the inverse diagonal. -/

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

def linked (p N s r k a x y : PTm n) :=
  let D := diagonal p N s r k a
  product p N s D x ≐ product p N s y D

def forward (p N s D x : PTm n) := twoSided p N s D (reciprocal p N s D) x

ipra_subst linked
ipra_subst forward

theorem forward_link (p N s r k a x : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] isUnit p a) :
    Γ ⊢[PRAAx] linked p N s r k a x (forward p N s (diagonal p N s r k a) x) := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have h := diag_belongs p N s r k a f ha
  refine Prf.eqSymm ((product_assoc _ _ _ _ _ _ hp hn).eqTrans ?_)
  exact (product_congr _ _ _ (.eqRefl _) (left_inverse _ _ _ _ hp hn h.andE₁ h.andE₂)).eqTrans
    (right_identity _ _ _ _ hp hn (product_lt _ _ _ _ _ hp hn))

theorem backward_link (p N s r k a y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] isUnit p a) (hy : Γ ⊢[PRAAx] lt y (volume p N s)) :
    Γ ⊢[PRAAx] linked p N s r k a (ChainList.transform p N s (diagonal p N s r k a) y) y := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  have h := diag_belongs p N s r k a f ha
  refine (product_assoc _ _ _ _ _ _ hp hn).eqSymm.eqTrans (product_congr _ _ _ ?_ (.eqRefl _))
  exact (product_assoc _ _ _ _ _ _ hp hn).eqSymm.eqTrans
    ((product_congr _ _ _ (right_inverse _ _ _ _ hp hn h.andE₂) (.eqRefl _)).eqTrans
      (left_identity _ _ _ _ hp hn hy))

theorem linked_entry (p N s r k a x y l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] linked p N s r k a x y)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (weight r k a i * cell p N x l i j) p ≐
      rem (weight r k a j * cell p N y l i j) p := by
  unfold linked at h
  refine (left_product _ _ _ _ _ _ _ _ _ _ hp hl hi hj).eqSymm.eqTrans ?_
  ipra_rw [h] using [subst_cell]
  exact right_product _ _ _ _ _ _ _ _ _ _ hp hl hi hj

#print axioms forward_link
#print axioms backward_link
#print axioms linked_entry

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
