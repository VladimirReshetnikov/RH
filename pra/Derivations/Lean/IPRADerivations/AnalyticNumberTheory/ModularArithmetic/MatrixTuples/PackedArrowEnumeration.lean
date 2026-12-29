import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearEnumeration
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowReversal

/-! # Reversing a shear index along a pair of arrows

Decode a label and a solution in the source frame, transport and
negate both words, then take their index in the target frame.
Exchanging the arrows recovers the source index exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalSlicedFrame (arrowPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e m b c r t A P B C D U X Y Z V S T K L R z i : PTm n}

def frameReadLabel (p a m b r K B C D U i : PTm n) :=
  let k := a+one
  shearReadLabel (pw p k) b r (packedBlock p k C B K m b b) (packedBlock p k U D K m r r) i

def frameReadWord (p a m b r K B C D U i : PTm n) :=
  let k := a+one
  shearReadWord p (pw p k) b r (packedBlock p k C B K m b b) (packedBlock p k U D K m r r)
    (pw p a) i

def frameEncode (p a m b r K B C D U R z : PTm n) :=
  let k := a+one
  shearEncode p (pw p k) b r (packedBlock p k C B K m b b) (packedBlock p k U D K m r r)
    (pw p a) R z

ipra_subst frameReadLabel [subst_shearReadLabel,subst_packedBlock,subst_ap2]
ipra_subst frameReadWord [subst_shearReadWord,subst_packedBlock,subst_ap2]
ipra_subst frameEncode [subst_shearEncode,subst_packedBlock,subst_ap2]

theorem frameDegree_positive (a m b r K B C D U : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (frameDegree p a m b r K B C D U) :=
  shearDegree_positive b r _ _ hp (pw_one_le hp (a+one))

theorem frameRead_spec (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (hi : Γ ⊢[PRAAx] lt i (frameDegree p a m b (monus m b) K B C D U)) :
    let r := monus m b
    let R := frameReadLabel p a m b r K B C D U i
    let z := frameReadWord p a m b r K B C D U i
    Γ ⊢[PRAAx] frameMove p a m b r K B C D U R z ⋏ frameEncode p a m b r K B C D U R z ≐ i := by
  dsimp only [shearFrame] at x
  ipra_obtain ⟨_,_,_,_,_,counts⟩ := x
  exact shearRead_spec counts hi

theorem frameEncode_spec (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (move : Γ ⊢[PRAAx] frameMove p a m b (monus m b) K B C D U R z) :
    let r := monus m b
    let i := frameEncode p a m b r K B C D U R z
    Γ ⊢[PRAAx] lt i (frameDegree p a m b r K B C D U) ⋏
      frameReadLabel p a m b r K B C D U i ≐ R ⋏ frameReadWord p a m b r K B C D U i ≐ z := by
  dsimp only [shearFrame] at x
  ipra_obtain ⟨_,_,_,_,_,counts⟩ := x
  exact shearEncode_spec counts move

def indexedArrow (p a m b r K B C D U S T i : PTm n) :=
  arrowMove p a m b r K B C D U S T (frameReadLabel p a m b r K B C D U i)
    (frameReadWord p a m b r K B C D U i)

def reverseArrowIndex (p a m b r c t K B C D U L X Y Z V S T i : PTm n) :=
  let Q := pw p (a+one)
  let H := arrowBlock p a Y B T m c b
  let J := arrowBlock p a U Z S m r t
  let R := frameReadLabel p a m b r K B C D U i
  let z := frameReadWord p a m b r K B C D U i
  frameEncode p a m c t L X Y Z V (reverseLabel p Q c b r t H R J) (reverseWord Q c b r t H z J)

ipra_subst indexedArrow [subst_arrowMove,subst_frameReadLabel,subst_frameReadWord]
ipra_subst reverseArrowIndex [subst_frameEncode,subst_reverseLabel,subst_reverseWord,
  subst_frameReadLabel,subst_frameReadWord,subst_arrowBlock,subst_ap2]

private theorem reindex {R' z' W y H J : PTm n}
    (label : Γ ⊢[PRAAx] R' ≐ W) (word : Γ ⊢[PRAAx] z' ≐ y)
    (backLabel : Γ ⊢[PRAAx] reverseLabel p (pw p (a+one)) b c t r H W J ≐ R)
    (backWord : Γ ⊢[PRAAx] reverseWord (pw p (a+one)) b c t r H y J ≐ z)
    (edge : Γ ⊢[PRAAx] arrowMove p a m c t L X Y Z V T S W y)
    (index : Γ ⊢[PRAAx] frameEncode p a m b r K B C D U R z ≐ i) :
    Γ ⊢[PRAAx] arrowMove p a m c t L X Y Z V T S R' z' ⋏
      frameEncode p a m b r K B C D U
        (reverseLabel p (pw p (a+one)) b c t r H R' J)
        (reverseWord (pw p (a+one)) b c t r H z' J) ≐ i := by
  ipra_rw [label,word,backLabel,backWord] using
    [subst_arrowMove,subst_frameEncode,subst_reverseLabel,subst_reverseWord]
  exact .andI edge index

theorem indexedArrow_reverse (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (y : Γ ⊢[PRAAx] shearFrame p a e P m c L X Y Z V)
    (pair : Γ ⊢[PRAAx] arrowPair p a e (a+one) m A P K L S T)
    (hi : Γ ⊢[PRAAx] lt i (frameDegree p a m b (monus m b) K B C D U))
    (edge : Γ ⊢[PRAAx] indexedArrow p a m b (monus m b) K B C D U S T i) :
    let r := monus m b
    let t := monus m c
    let j := reverseArrowIndex p a m b r c t K B C D U L X Y Z V S T i
    Γ ⊢[PRAAx] lt j (frameDegree p a m c t L X Y Z V) ⋏
      indexedArrow p a m c t L X Y Z V T S j ⋏
      reverseArrowIndex p a m c t b r L X Y Z V K B C D U T S j ≐ i := by
  have read := frameRead_spec x hi
  have target := y
  dsimp only [shearFrame] at x y
  ipra_obtain ⟨_,_,u,ik,ck,_⟩ := x
  ipra_obtain ⟨_,_,v,il,cl,_⟩ := y
  unfold indexedArrow at edge
  have rev := arrowMove_reverse hp he u v (.andI ik ck) (.andI il cl) pair edge
  have enc := frameEncode_spec target rev.andE₁.andE₁
  exact .andI enc.andE₁ (reindex enc.andE₂.andE₁ enc.andE₂.andE₂
    rev.andE₂.andE₁ rev.andE₂.andE₂.andE₁ rev.andE₁ read.andE₂)

#print axioms frameDegree_positive
#print axioms frameRead_spec
#print axioms frameEncode_spec
#print axioms indexedArrow_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
