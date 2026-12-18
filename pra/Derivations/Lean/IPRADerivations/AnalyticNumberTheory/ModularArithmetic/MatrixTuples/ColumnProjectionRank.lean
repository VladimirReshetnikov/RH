import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMixedProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameFactor

/-! # The first overlap with the image of a growing frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b k t l A P V : PTm n}

theorem append_projection_frame (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] N ≐ b+t) (hl : Γ ⊢[PRAAx] l ≐ b+k)
    (f : Γ ⊢[PRAAx] frameTest p N k (paddedProjection p N b t k A P) ≐ one) :
    Γ ⊢[PRAAx] frameTest p N l (horizontal p N b (headIn p b t) (PackedRectangle.mul p N N k A P)) ≐ one := by
  have u := le_trans Common.one_le_two hp
  let L := frameInverse p N k (paddedProjection p N b t k A P)
  let R := PackedRectangle.mul p k t N (PackedRectangle.mul p k N t L (tailIn p b t)) (tailOut p b t)
  refine horizontal_frame (R := R) hp hl (headIn_lt u hb) (mul_lt _ _ _ _ _ u) (headIn_frame hp hb) ?_ ?_
  · refine (PackedRectangle.mul_assoc k t N k _ _ _ u).eqTrans
      ((PackedRectangle.mul_assoc k N t k L (tailIn p b t) _ u).eqTrans ?_)
    exact (frameInverse_spec f).andE₂
  exact (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_headIn hp hb)).eqTrans (PackedRectangle.mul_zero _ _ _ _ u))

theorem overlap_positive (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] N ≐ b+t) (hl : Γ ⊢[PRAAx] l ≐ b+k) (hk : Γ ⊢[PRAAx] le k N)
    (fail : Γ ⊢[PRAAx] frameTest p N l (horizontal p N b (headIn p b t) (PackedRectangle.mul p N N k A P)) ≐ zero) :
    Γ ⊢[PRAAx] le one (nullity p N k (paddedProjection p N b t k A P)) := by
  ipra_cases (lt_or_le zero (nullity p N k (paddedProjection p N b t k A P))) as [pos,small]
    with [hf,hb,hl,hk,fail]
  · exact pos
  have h := frame_of_nullity_zero hf hk (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hf.andE₁))
    (le_antisymm small (zero_le _))
  exact Foundations.BoundedReflection.one_ne_zero _ ((append_projection_frame hf.andE₁ hb hl h).eqSymm.eqTrans fail)

theorem commonFrame_frame (hp : Γ ⊢[PRAAx] le two p)
    (f : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (hP : Γ ⊢[PRAAx] lt P (size p N k)) (fP : Γ ⊢[PRAAx] frameTest p N k P ≐ one)
    (h : Γ ⊢[PRAAx] kernelFrame p N k a (paddedProjection p N b t k A P) V) :
    Γ ⊢[PRAAx] frameTest p N a (commonFrame p N a k A P V) ≐ one :=
  frameTest_mul hp h.andE₁ (frameTest_mul hp hP f fP) h.andE₂.andE₁

theorem overlap_le (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (f : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (hP : Γ ⊢[PRAAx] lt P (size p N k)) (fP : Γ ⊢[PRAAx] frameTest p N k P ≐ one) :
    Γ ⊢[PRAAx] le (nullity p N k (paddedProjection p N b t k A P)) b := by
  have h := (nullity_spec N k (paddedProjection p N b t k A P) hp).andE₁
  exact factor_width hp (commonFrame_frame hp f hP fP h) (projection_inclusion hp hb h)

def overlapLift (p N b k A P V : PTm n) :=
  PackedRectangle.mul p k b b V (frameInverse p b b (upperPart p b (monus N b) b (commonFrame p N b k A P V)))

ipra_subst overlapLift [subst_mul,subst_frameInverse,subst_upperPart,subst_commonFrame]

theorem overlap_full (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le b N)
    (f : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (hP : Γ ⊢[PRAAx] lt P (size p N k)) (fP : Γ ⊢[PRAAx] frameTest p N k P ≐ one)
    (e : Γ ⊢[PRAAx] nullity p N k (paddedProjection p N b (monus N b) k A P) ≐ b) :
    let V := kernelBasis p N k (paddedProjection p N b (monus N b) k A P)
    Γ ⊢[PRAAx] PackedRectangle.mul p N k b (PackedRectangle.mul p N N k A P)
      (overlapLift p N b k A P V) ≐ headIn p b (monus N b) := by
  have u := le_trans Common.one_le_two hp
  have h := (nullity_spec N k (paddedProjection p N b (monus N b) k A P) hp).andE₁
  ipra_rw [e] at h using [subst_kernelFrame]
  exact recover_shared_frame hp (headIn_lt u (eq_add_of_le hb)) (upperPart_lt _ _ _ _ u)
    (commonFrame_frame hp f hP fP h) (projection_inclusion hp (eq_add_of_le hb) h) (.eqRefl _)

#print axioms append_projection_frame
#print axioms overlap_positive
#print axioms overlap_le
#print axioms overlap_full

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
