import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIntertwinerNorm
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBlockSum

/-! # Rectangular cancellation gives all proper-prefix tests -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d r S y j : PTm n} {f : ZB}

def blockTest (f : ZB) (p d r S y j : PTm n) :=
  stable p (d*r) S (d*j) ⋏
    blockCancellation f p (d*r) (d*j) S (inputs p (d*r) d S y)

def blockTests (f : ZB) (p d r S y : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift r) ⟶
    blockTest f (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift S) (Syn.shift y) (var 0))

ipra_subst blockTest [subst_stable,subst_blockCancellation,subst_inputs]
ipra_subst blockTests [Syn.shift_subst,Syn.subst_shift,subst_blockTest]

theorem proper_of_blocks (hf : Γ ⊢[PRAAx] field p (d*r))
    (h : Γ ⊢[PRAAx] blockTests f p d r S y) :
    Γ ⊢[PRAAx] properCancellation f p d r S y := by
  unfold properCancellation
  ipra_enter [hj1,hj] with [hf] using [subst_field,subst_cancelTest]
  unfold blockTests at h
  have a := (h.allOpen.wk.wk.impE hj1).impE hj
  exact .andI a.andE₁ (fixed_zero_of_blocks hf (mul_le_mul_left _ (le_of_lt hj)) a.andE₂)

#print axioms proper_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
