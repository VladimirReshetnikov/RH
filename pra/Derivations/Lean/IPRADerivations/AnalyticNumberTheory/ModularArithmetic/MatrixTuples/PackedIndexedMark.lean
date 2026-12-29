import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowEnumeration

/-! # The two level marks of an indexed arrow

Read both changes of basis at the selected solution word. At the
opposite endpoint, decoding the reversed index and exchanging the
arrows interchanges their two residues modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (modAt subst_modAt transAt)
open LeanProofs.IPRA.Analysis.RationalSlicedFrame (arrowPair readForward subst_readForward
  readBackward subst_readBackward)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e m b c t A P B C D U X Y Z V S T K L G F i j : PTm n}

def indexedForward (p a m b r K B C D U S i : PTm n) :=
  let z := frameReadWord p a m b r K B C D U i
  readForward p a m (liftedMove p a m b r B U z) S

def indexedBackward (p a m b r K B C D U T i : PTm n) :=
  let z := frameReadWord p a m b r K B C D U i
  readBackward p a m (liftedMove p a m b r B U z) T

def indexedMarks (p a m b r K B C D U S T i G F : PTm n) :=
  modAt p one (indexedForward p a m b r K B C D U S i) G m m ⋏
    modAt p one (indexedBackward p a m b r K B C D U T i) F m m

def markedArrow (p a m b r K B C D U S T i G F : PTm n) :=
  indexedArrow p a m b r K B C D U S T i ⋏ indexedMarks p a m b r K B C D U S T i G F

ipra_subst indexedForward [subst_readForward,subst_liftedMove,subst_frameReadWord]
ipra_subst indexedBackward [subst_readBackward,subst_liftedMove,subst_frameReadWord]
ipra_subst indexedMarks [subst_modAt,subst_indexedForward,subst_indexedBackward]
ipra_subst markedArrow [subst_indexedArrow,subst_indexedMarks]

private theorem marks_of_read {z : PTm n}
    (word : Γ ⊢[PRAAx] frameReadWord p a m c t L X Y Z V j ≐ z)
    (h : let N := liftedMove p a m c t X V z
      Γ ⊢[PRAAx] modAt p one (readForward p a m N T) F m m ⋏
        modAt p one (readBackward p a m N S) G m m) :
    Γ ⊢[PRAAx] indexedMarks p a m c t L X Y Z V T S j F G := by
  dsimp only [indexedMarks,indexedForward,indexedBackward]
  ipra_rw [word] using [subst_modAt,subst_readForward,subst_readBackward,subst_liftedMove]
  exact h

theorem indexedArrow_reverse_marks (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (y : Γ ⊢[PRAAx] shearFrame p a e P m c L X Y Z V)
    (pair : Γ ⊢[PRAAx] arrowPair p a e (a+one) m A P K L S T)
    (edge : Γ ⊢[PRAAx] indexedArrow p a m b (monus m b) K B C D U S T i) :
    let r := monus m b
    let t := monus m c
    let j := reverseArrowIndex p a m b r c t K B C D U L X Y Z V S T i
    Γ ⊢[PRAAx] indexedMarks p a m c t L X Y Z V T S j
      (indexedBackward p a m b r K B C D U T i) (indexedForward p a m b r K B C D U S i) := by
  have target := y
  dsimp only [shearFrame] at x y
  ipra_obtain ⟨_,_,u,ik,ck,_⟩ := x
  ipra_obtain ⟨_,_,v,il,cl,_⟩ := y
  unfold indexedArrow at edge
  have rev := arrowMove_reverse hp he u v (.andI ik ck) (.andI il cl) pair edge
  have enc := frameEncode_spec target rev.andE₁.andE₁
  exact marks_of_read enc.andE₂.andE₂ rev.andE₂.andE₂.andE₂

theorem indexedMarks_reverse (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (y : Γ ⊢[PRAAx] shearFrame p a e P m c L X Y Z V)
    (pair : Γ ⊢[PRAAx] arrowPair p a e (a+one) m A P K L S T)
    (edge : Γ ⊢[PRAAx] indexedArrow p a m b (monus m b) K B C D U S T i)
    (marks : Γ ⊢[PRAAx] indexedMarks p a m b (monus m b) K B C D U S T i G F) :
    let r := monus m b
    let t := monus m c
    let j := reverseArrowIndex p a m b r c t K B C D U L X Y Z V S T i
    Γ ⊢[PRAAx] indexedMarks p a m c t L X Y Z V T S j F G := by
  have rev := indexedArrow_reverse_marks hp he x y pair edge
  exact .andI (transAt hp rev.andE₁ marks.andE₂) (transAt hp rev.andE₂ marks.andE₁)

theorem markedArrow_reverse (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (y : Γ ⊢[PRAAx] shearFrame p a e P m c L X Y Z V)
    (pair : Γ ⊢[PRAAx] arrowPair p a e (a+one) m A P K L S T)
    (hi : Γ ⊢[PRAAx] lt i (frameDegree p a m b (monus m b) K B C D U))
    (edge : Γ ⊢[PRAAx] markedArrow p a m b (monus m b) K B C D U S T i G F) :
    let r := monus m b
    let t := monus m c
    let j := reverseArrowIndex p a m b r c t K B C D U L X Y Z V S T i
    Γ ⊢[PRAAx] lt j (frameDegree p a m c t L X Y Z V) ⋏
      markedArrow p a m c t L X Y Z V T S j F G ⋏
      reverseArrowIndex p a m c t b r L X Y Z V K B C D U T S j ≐ i := by
  have rev := indexedArrow_reverse hp he x y pair hi edge.andE₁
  have marks := indexedMarks_reverse hp he x y pair edge.andE₁ edge.andE₂
  exact .andI rev.andE₁ (.andI (.andI rev.andE₂.andE₁ marks) rev.andE₂.andE₂)

#print axioms indexedArrow_reverse_marks
#print axioms indexedMarks_reverse
#print axioms markedArrow_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
