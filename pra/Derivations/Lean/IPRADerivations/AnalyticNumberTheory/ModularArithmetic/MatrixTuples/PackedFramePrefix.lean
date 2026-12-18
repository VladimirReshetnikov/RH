import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedInvariantFrames
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameChoices

/-! # Every extension of a split invariant frame passes the residual test -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d k T B M V : PTm n}

def frameResidual (p t l M : PTm n) := residual p t l M (frameInverse p t l M)

def choiceData (p t d k T B M : PTm n) := filterData p t d T B (frameResidual p t (d*k) M)

ipra_subst frameResidual [subst_residual,subst_frameInverse]
ipra_subst choiceData [subst_filterData,subst_frameResidual]

theorem frame_prefix (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (size p d d))
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k))) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] neg (inst2 frameBody (horizontal p t (d*k) M V) (frameData p t d (succ k) T B) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T B) ≐ zero) ⋏
      neg (inst2 outsideTest V (choiceData p t d k T B M) ≐ zero) := by
  have a := of_frameBody e
  have b := horizontal_frame_parts hp (mul_succ _ _) hm hv a.andE₂
  have c := restrict_append hp hd hm hv hb a.andE₁
  exact .andI (frameBody_of c.andE₁ b.andE₁)
    (outside_of_splitter _ hp hd hv c.andE₂ b.andE₂.andE₁ b.andE₂.andE₂)

theorem choices_of_frame {S : PTm 2} {z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z) (hm : Γ ⊢[PRAAx] lt M (size p t (d*k)))
    (e : Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T B) ≐ zero)) :
    Γ ⊢[PRAAx] outsideCount p t d T B (frameResidual p t (d*k) M) ≐
      monus (homCount p t d T B) (pw (pw p d) k) :=
  frame_choices hp hd hc hm (frameInverse_spec (of_frameBody e).andE₂).andE₂ (of_frameBody e).andE₁

#print axioms frame_prefix
#print axioms choices_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
