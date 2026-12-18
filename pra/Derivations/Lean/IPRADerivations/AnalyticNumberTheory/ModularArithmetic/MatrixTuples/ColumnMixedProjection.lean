import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIntersection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMixedMeet

/-! # Projecting an arbitrary frame below a coordinate prefix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a s b t k A B P D V Y K H : PTm n}

/-- Padding the projected frame with zeroes keeps the height at N, so
factoring through its kernel never needs a separate image-width bound. -/
def paddedProjection (p N b t k A P : PTm n) :=
  PackedRectangle.mul p N t k (tailIn p b t) (PackedRectangle.mul p t N k (tailOut p b t)
    (PackedRectangle.mul p N N k A P))

ipra_subst paddedProjection [subst_mul,subst_tailIn,subst_tailOut]

theorem projection_inclusion (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (h : Γ ⊢[PRAAx] kernelFrame p N k a (paddedProjection p N b t k A P) V) :
    let J := commonFrame p N a k A P V
    Γ ⊢[PRAAx] PackedRectangle.mul p N b a (headIn p b t) (upperPart p b t a J) ≐ J := by
  have u := le_trans Common.one_le_two hp
  refine headIn_upper hp hb (mul_lt _ _ _ _ _ u) ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans ?_)
  refine (mul_eq _ _ _ _ (frame_recovers hp (tailOut_tailIn hp hb) (mul_lt _ _ _ _ _ u)).eqSymm
    (.eqRefl _)).eqTrans ?_
  exact (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) h.andE₂.andE₂).eqTrans (PackedRectangle.mul_zero _ _ _ _ u))

def mixedFactor (p N a s b t k A P D V : PTm n) :=
  PackedRectangle.mul p s N t
    (fromKernel p N k a s (paddedProjection p N b t k A P) (PackedRectangle.mul p s N k D P) V)
    (tailIn p b t)

ipra_subst mixedFactor [subst_mul,subst_tailIn,subst_fromKernel,subst_paddedProjection]

theorem mixedFactor_on_frame (hf : Γ ⊢[PRAAx] field p N) (hd : Γ ⊢[PRAAx] field p k)
    (hk : Γ ⊢[PRAAx] le k N)
    (h : Γ ⊢[PRAAx] maximalKernel p N k a (paddedProjection p N b t k A P) V)
    (e : Γ ⊢[PRAAx] PackedRectangle.mul p s k a (PackedRectangle.mul p s N k D P) V ≐ zero) :
    let Y := mixedFactor p N a s b t k A P D V
    Γ ⊢[PRAAx] PackedRectangle.mul p s N k
      (PackedRectangle.mul p s t N Y (PackedRectangle.mul p t N N (tailOut p b t) A)) P ≐
      PackedRectangle.mul p s N k D P := by
  have u := le_trans Common.one_le_two hf.andE₁
  have r := through_kernel hf hd (le_trans (Common.monus_le_self _ _) hk) h (mul_lt _ _ _ _ _ u) e
  exact (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u)).eqTrans
      ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans r))

theorem mixed_intersection_data (hf : Γ ⊢[PRAAx] field p N) (hd : Γ ⊢[PRAAx] field p k)
    (hk : Γ ⊢[PRAAx] le k N) (ha : Γ ⊢[PRAAx] N ≐ a+s) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (h : Γ ⊢[PRAAx] maximalKernel p N k a (paddedProjection p N b t k A P) V)
    (c : Γ ⊢[PRAAx] basisChange p N K H)
    (j : Γ ⊢[PRAAx] PackedRectangle.mul p N N a K (headIn p a s) ≐ commonFrame p N a k A P V) :
    let J := commonFrame p N a k A P V
    let B := PackedRectangle.mul p N N N H A
    let D := projectedRows p N s a A H
    let Y := mixedFactor p N a s b t k A P D V
    let Z := sub p s N D (PackedRectangle.mul p s t N Y (PackedRectangle.mul p t N N (tailOut p b t) A))
    Γ ⊢[PRAAx] mixedMeet p N a s b t k A P K B J (upperPart p b t a J) V Y Z := by
  have hp := hf.andE₁
  have u := le_trans Common.one_le_two hp
  have r := mixedFactor_on_frame hf hd hk h (projectedRows_kill_frame hp ha c j)
  refine .andI (frame_recovers hp (basisChange_reverse hp c) hA)
    (.andI j (.andI (projection_inclusion hp hb h.andE₁) (.andI (.eqRefl _) ?_)))
  exact .andI (add_sub_left _ u (mul_lt _ _ _ _ _ u)).eqSymm (sub_kills u (mul_lt _ _ _ _ _ u) r)

#print axioms mixed_intersection_data
#print axioms projection_inclusion
#print axioms mixedFactor_on_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
