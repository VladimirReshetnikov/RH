import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowBlocks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEdgeReversal

/-! # Swapping the cleared arrows reverses the move

Use the same two matrices in the opposite order. The new
integral basis changes agree with the original inverse pair
modulo p. The block formulas give the original two words exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e m b c r t A P B C D U X Y Z V S T K L R z : PTm n}

private theorem change_words {H J H' J' W y : PTm n}
    (hq : Γ ⊢[PRAAx] H ≐ H') (jq : Γ ⊢[PRAAx] J ≐ J')
    (label : Γ ⊢[PRAAx] reverseLabel p (pw p (a+one)) c b r t H' R J' ≐ W)
    (word : Γ ⊢[PRAAx] reverseWord (pw p (a+one)) c b r t H' z J' ≐ y) :
    Γ ⊢[PRAAx] reverseLabel p (pw p (a+one)) c b r t H R J ≐ W ⋏
      reverseWord (pw p (a+one)) c b r t H z J ≐ y := by
  ipra_rw [hq,jq] using [subst_reverseWord,subst_reverseLabel]
  exact .andI label word

private theorem restore_read {G F G' F' W y : PTm n}
    (move : Γ ⊢[PRAAx] frameMove p a m c t L X Y Z V W y)
    (g : Γ ⊢[PRAAx] integralRect p G' m m) (f : Γ ⊢[PRAAx] integralRect p F' m m)
    (hg : Γ ⊢[PRAAx] modAt p one G' F m m) (hf : Γ ⊢[PRAAx] modAt p one F' G m m)
    (eq : let N := liftedMove p a m c t X V y
      Γ ⊢[PRAAx] readForward p a m N T ≐ G' ⋏ readBackward p a m N S ≐ F') :
    let N := liftedMove p a m c t X V y
    Γ ⊢[PRAAx] arrowMove p a m c t L X Y Z V T S W y ⋏
      modAt p one (readForward p a m N T) F m m ⋏ modAt p one (readBackward p a m N S) G m m := by
  dsimp only [arrowMove]
  ipra_rw [eq.andE₁,eq.andE₂] using [subst_integralRect,subst_modAt]
  exact ipra_and [ipra_and [move,g,f],hg,hf]

private theorem restore_words {G F W W' y y' H J : PTm n}
    (ew : Γ ⊢[PRAAx] W ≐ W') (ey : Γ ⊢[PRAAx] y ≐ y')
    (words : Γ ⊢[PRAAx] reverseLabel p (pw p (a+one)) b c t r H W' J ≐ R ⋏
      reverseWord (pw p (a+one)) b c t r H y' J ≐ z)
    (h : let N := liftedMove p a m c t X V y'
      Γ ⊢[PRAAx] arrowMove p a m c t L X Y Z V T S W' y' ⋏
        modAt p one (readForward p a m N T) F m m ⋏ modAt p one (readBackward p a m N S) G m m) :
    let N := liftedMove p a m c t X V y
    Γ ⊢[PRAAx] arrowMove p a m c t L X Y Z V T S W y ⋏
      reverseLabel p (pw p (a+one)) b c t r H W J ≐ R ⋏
      reverseWord (pw p (a+one)) b c t r H y J ≐ z ⋏
      modAt p one (readForward p a m N T) F m m ⋏ modAt p one (readBackward p a m N S) G m m := by
  dsimp only
  ipra_rw [ew,ey] using [subst_arrowMove,subst_reverseWord,subst_reverseLabel,subst_modAt,
    subst_readForward,subst_readBackward,subst_liftedMove]
  exact ipra_and [h.andE₁,words.andE₁,words.andE₂,h.andE₂]

private theorem block_eq {G F k : PTm n} (Y X : PTm n) (m b c : PTm n)
    (eq : Γ ⊢[PRAAx] G ≐ F) :
    Γ ⊢[PRAAx] packedBlock p k Y X G m b c ≐ packedBlock p k Y X F m b c := by
  ipra_rw [eq] using [subst_packedBlock]

theorem arrowMove_reverse (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (u : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (v : Γ ⊢[PRAAx] plane p e (a+one) P m c t X Y Z V)
    (ik : Γ ⊢[PRAAx] respects p (a+(a+one)) m r b U B K)
    (il : Γ ⊢[PRAAx] respects p (a+(a+one)) m t c V X L)
    (pair : Γ ⊢[PRAAx] arrowPair p a e (a+one) m A P K L S T)
    (edge : Γ ⊢[PRAAx] arrowMove p a m b r K B C D U S T R z) :
    let Q := pw p (a+one)
    let H := arrowBlock p a Y B T m c b
    let J := arrowBlock p a U Z S m r t
    let W := reverseLabel p Q c b r t H R J
    let y := reverseWord Q c b r t H z J
    let M := liftedMove p a m b r B U z
    let N := liftedMove p a m c t X V y
    let H' := arrowBlock p a C X S m b c
    let J' := arrowBlock p a V D T m t r
    Γ ⊢[PRAAx] arrowMove p a m c t L X Y Z V T S W y ⋏
      reverseLabel p Q b c t r H' W J' ≐ R ⋏ reverseWord Q b c t r H' y J' ≐ z ⋏
      modAt p one (readForward p a m N T) (readBackward p a m M T) m m ⋏
      modAt p one (readBackward p a m N S) (readForward p a m M S) m m := by
  ipra_obtain ⟨g,f,gf,fg,act⟩ := arrowMove_data hp he u v pair edge
  ipra_obtain ⟨rev,g',f',label,word,hg,hf⟩ :=
    frameMove_reversal hp u v ik il g f gf fg act edge.andE₁
  unfold plane at u v
  ipra_obtain ⟨_,_,_,_,_,_,_,ub,_⟩ := u
  ipra_obtain ⟨_,_,_,_,_,_,_,vx,_⟩ := v
  let Q := pw p (a+one)
  let M := liftedMove p a m b r B U z
  let G := readForward p a m M S
  let F := readBackward p a m M T
  let y := reverseWord Q c b r t (packedBlock p (a+one) Y B F m c b) z
    (packedBlock p (a+one) U Z G m r t)
  let N := liftedMove p a m c t X V y
  have old := arrow_blocks p a c t Y Z S T z ub
  have new := arrow_blocks p a b r C D T S y vx
  have eq := read_crossed_code p a (rationalLift Q b r z) S T N ub
  have h := restore_read rev g'.andE₁ f'.andE₁ hg hf eq
  have orig := change_words (p := p) (a := a) (c := c) (b := b) (r := r) (t := t) (R := R)
    (z := z) old.andE₁ old.andE₂ (.eqRefl _) (.eqRefl _)
  have r := change_words (new.andE₁.eqTrans (block_eq C X m b c eq.andE₂))
    (new.andE₂.eqTrans (block_eq V D m t r eq.andE₁)) label word
  exact restore_words orig.andE₁ orig.andE₂ r h

#print axioms arrowMove_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
