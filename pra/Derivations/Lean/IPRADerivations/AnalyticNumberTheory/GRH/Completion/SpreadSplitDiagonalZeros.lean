import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalAction

/-! Conjugation by a unit diagonal preserves every zero.
Consequently the transformed block layout can be read back
at the original addresses, in either direction. -/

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

def adjacent (p N s r k a x y : PTm n) :=
  linked p N s r k a x y ⋎ linked p N s r k a y x

ipra_subst adjacent

private theorem cancel_zero (p r k a i j x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (hy : Γ ⊢[PRAAx] lt y p)
    (e : Γ ⊢[PRAAx] rem (weight r k a i*x) p ≐ rem (weight r k a j*y) p)
    (z : Γ ⊢[PRAAx] x ≐ zero) : Γ ⊢[PRAAx] y ≐ zero := by
  ipra_rw [z,mul_zero,rem_zero] at e
  exact (Euler.rem_small hp hy).eqSymm.eqTrans
    (SpreadKrylov.cancel_edge _ _ _ hp (PowerResidue.cop_pw hp ha _) e.eqSymm)

theorem preserve_zero (p N s r k a x y l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (h : Γ ⊢[PRAAx] adjacent p N s r k a x y)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (z : Γ ⊢[PRAAx] cell p N x l i j ≐ zero) : Γ ⊢[PRAAx] cell p N y l i j ≐ zero := by
  have hy : Γ ⊢[PRAAx] lt (cell p N y l i j) p := Euler.rem_lt hp _
  ipra_cases h as [fwd,back] with [hp,ha,hl,hi,hj,z,hy]
  · exact cancel_zero _ _ _ _ _ _ _ _ hp ha hy (linked_entry _ _ _ _ _ _ _ _ _ _ _ hp fwd hl hi hj) z
  · exact cancel_zero _ _ _ _ _ _ _ _ hp ha hy (linked_entry _ _ _ _ _ _ _ _ _ _ _ hp back hl hi hj).eqSymm z

def block (p r k s i : PTm n) := layout blockDigits p (dimension r k) s i (blockParams r k s)
def read (p r k s y : PTm n) := unpack blockReader p (dimension r k) (upper r k*s) (blockParams r k s) y

ipra_subst block
ipra_subst read

theorem restore_entry (p r k s a u y l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (hu : Γ ⊢[PRAAx] lt u (pw p (upper r k*s)))
    (h : Γ ⊢[PRAAx] adjacent p (dimension r k) s r k a (block p r k s u) y)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] cell p (dimension r k) (block p r k s (read p r k s y)) l i j ≐
      cell p (dimension r k) y l i j := by
  refine (layout_cell _ _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ?_
  ipra_cases (lt_or_le (inst3 blockDigits i j (pairT l (blockParams r k s))) (upper r k*s))
    as [low,high] with [hp,ha,hu,h,hl,hi,hj]
  · exact return_cell _ _ _ _ _ _ _ _ _ _ hp (block_return _ _ _ _ _ _ hl hj) low
  · have hv : _ ⊢[PRAAx] lt (read p r k s y) (pw p (upper r k*s)) := SpreadKrylov.below _ _ _ _ hp
    have pos := le_trans Common.one_le_two hp
    refine (coef_high_zero pos hv high).eqTrans (Prf.eqSymm ?_)
    exact preserve_zero _ _ _ _ _ _ _ _ _ _ _ hp ha h hl hi hj
      ((layout_cell _ _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans (coef_high_zero pos hu high))

#print axioms preserve_zero
#print axioms restore_entry

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
