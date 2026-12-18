import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKernelQuotient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrefixMeet

/-! # Computing the intersection with the image of a coordinate subspace -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a s b t A V K H J P : PTm n}

def lowerLeft (p N b t A : PTm n) :=
  restrictHead p N b t t (PackedRectangle.mul p t N N (tailOut p b t) A)

ipra_subst lowerLeft [subst_restrictHead,subst_mul,subst_tailOut]

def commonFrame (p N a k A P V : PTm n) :=
  PackedRectangle.mul p N k a (PackedRectangle.mul p N N k A P) V

ipra_subst commonFrame [subst_mul]

def meetFrame (p N a b t A V : PTm n) :=
  commonFrame p N a b A (headIn p b t) V

ipra_subst meetFrame [subst_commonFrame,subst_headIn]

theorem meetFrame_frame (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one) (h : Γ ⊢[PRAAx] kernelFrame p t b a (lowerLeft p N b t A) V) :
    Γ ⊢[PRAAx] frameTest p N a (meetFrame p N a b t A V) ≐ one :=
  frameTest_mul hp h.andE₁
    (frameTest_mul hp (headIn_lt (le_trans Common.one_le_two hp) hb) g (headIn_frame hp hb)) h.andE₂.andE₁

theorem meetFrame_inclusion (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (h : Γ ⊢[PRAAx] kernelFrame p t b a (lowerLeft p N b t A) V) :
    let J := meetFrame p N a b t A V
    Γ ⊢[PRAAx] PackedRectangle.mul p N b a (headIn p b t) (upperPart p b t a J) ≐ J := by
  have u := le_trans Common.one_le_two hp
  exact headIn_upper hp hb (mul_lt _ _ _ _ _ u) ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqSymm (.eqRefl _)).eqTrans h.andE₂.andE₂))

def projectedRows (p N s a A H : PTm n) :=
  PackedRectangle.mul p s N N (tailOut p a s) (PackedRectangle.mul p N N N H A)

ipra_subst projectedRows [subst_mul,subst_tailOut]

theorem projectedRows_kill_frame (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] N ≐ a+s)
    (k : Γ ⊢[PRAAx] basisChange p N K H)
    (j : Γ ⊢[PRAAx] PackedRectangle.mul p N N a K (headIn p a s) ≐ commonFrame p N a b A P V) :
    Γ ⊢[PRAAx] PackedRectangle.mul p s b a
      (PackedRectangle.mul p s N b (projectedRows p N s a A H) P) V ≐ zero := by
  have u := le_trans Common.one_le_two hp
  refine (mul_eq _ _ _ _ (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u) (.eqRefl _)).eqTrans
    ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans (Prf.eqTrans
      (mul_eq _ _ _ _ (.eqRefl _) ?_) (tailOut_headIn hp ha)))
  exact (mul_eq _ _ _ _ (PackedRectangle.mul_assoc _ _ _ _ _ _ _ u) (.eqRefl _)).eqTrans
    ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) j.eqSymm).eqTrans
      (frame_recovers hp k.andE₂.andE₂ (headIn_lt u ha))))

theorem projectedRows_kill (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] N ≐ a+s)
    (k : Γ ⊢[PRAAx] basisChange p N K H)
    (j : Γ ⊢[PRAAx] PackedRectangle.mul p N N a K (headIn p a s) ≐ meetFrame p N a b t A V) :
    Γ ⊢[PRAAx] PackedRectangle.mul p s b a
      (restrictHead p N b t s (projectedRows p N s a A H)) V ≐ zero :=
  projectedRows_kill_frame hp ha k j

theorem intersection_data (ht : Γ ⊢[PRAAx] field p t) (hd : Γ ⊢[PRAAx] field p b)
    (hl : Γ ⊢[PRAAx] le (monus b a) t) (ha : Γ ⊢[PRAAx] N ≐ a+s) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (h : Γ ⊢[PRAAx] maximalKernel p t b a (lowerLeft p N b t A) V)
    (k : Γ ⊢[PRAAx] basisChange p N K H)
    (j : Γ ⊢[PRAAx] PackedRectangle.mul p N N a K (headIn p a s) ≐ meetFrame p N a b t A V) :
    let J := meetFrame p N a b t A V
    let B := PackedRectangle.mul p N N N H A
    let D := projectedRows p N s a A H
    let M := PackedRectangle.mul p t N N (tailOut p b t) A
    let Y := throughHead p N b t a s M D V
    let Z := tailDiff p N b t s D (PackedRectangle.mul p s t N Y M)
    Γ ⊢[PRAAx] meetData p N a s b t A K B J (upperPart p b t a J) V Y Z := by
  have hp := ht.andE₁
  refine .andI (frame_recovers hp (basisChange_reverse hp k) hA)
    (.andI j (.andI (meetFrame_inclusion hp hb h.andE₁) (.andI (.eqRefl _) ?_)))
  exact through_tail ht hd hl hb h (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))
    (projectedRows_kill hp ha k j)

#print axioms intersection_data
#print axioms meetFrame_frame
#print axioms meetFrame_inclusion
#print axioms projectedRows_kill_frame
#print axioms projectedRows_kill

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
