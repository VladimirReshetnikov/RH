import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameEdge
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearArrows

/-! # Reversing a local edge between two chosen frames

The return edge uses the inverse isomorphism. Its own transition
blocks recover both original parameters exactly, even though the
two chosen frames and the transported basis can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 2690000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a m b c r t e A l P B C D U X Y Z V F G K L R z : PTm n}

theorem frameMove_reversal (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (v : Γ ⊢[PRAAx] plane p l (a+one) P m c t X Y Z V)
    (ik : Γ ⊢[PRAAx] respects p (a+(a+one)) m r b U B K)
    (il : Γ ⊢[PRAAx] respects p (a+(a+one)) m t c V X L)
    (g : Γ ⊢[PRAAx] respects p (a+(a+one)) m r c U X G)
    (f : Γ ⊢[PRAAx] respects p (a+(a+one)) m t b V B F)
    (gf : Γ ⊢[PRAAx] modAt p (a+one) (matMul G F m m m) (identityMat m) m m)
    (fg : Γ ⊢[PRAAx] modAt p (a+one) (matMul F G m m m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p (a+one) (matMul (destination p a m b r K B U z) G m m m)
      (matMul G L m m m) m m)
    (move : Γ ⊢[PRAAx] frameMove p a m b r K B C D U R z) :
    let k := a+one
    let Q := pw p k
    let H := packedBlock p k Y B F m c b
    let J := packedBlock p k U Z G m r t
    let S := reverseLabel p Q c b r t H R J
    let y := reverseWord Q c b r t H z J
    let M := liftedMove p a m b r B U z
    let N := liftedMove p a m c t X V y
    let G' := crossPlus N F M m
    let F' := crossMinus M G N m
    let H' := packedBlock p k C X F' m b c
    let J' := packedBlock p k V D G' m t r
    Γ ⊢[PRAAx] frameMove p a m c t L X Y Z V S y ⋏
      respects p (a+k) m t b V B G' ⋏ respects p (a+k) m r c U X F' ⋏
      reverseLabel p Q b c t r H' S J' ≐ R ⋏ reverseWord Q b c t r H' y J' ≐ z ⋏
      modAt p one G' F m m ⋏ modAt p one F' G m m := by
  intro k Q H J S y M N G' F' H' J'
  have cmp := frameMove_comparison hp u v ik il g f gf fg act move
  have eq := (pw_add (Γ := Γ) p a one).eqTrans (congrMul (.eqRefl _) (pw_one p))
  ipra_obtain ⟨rev,label,word⟩ := frameComparison_reversal hp.andE₁ eq cmp move
  ipra_obtain ⟨f',g',fg',gf',top,bot⟩ :=
    packed_reverse_bases hp u v g f gf move.andE₂.andE₁
  refine ipra_and [rev,g',f',?_,?_,gf',fg']
  · unfold H' J'
    ipra_rw [top,bot] using [subst_reverseLabel]
    exact label
  · unfold H' J'
    ipra_rw [top,bot] using [subst_reverseWord]
    exact word

theorem frameEdge_reverse (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (v : Γ ⊢[PRAAx] plane p l (a+one) P m c t X Y Z V)
    (ik : Γ ⊢[PRAAx] respects p (a+(a+one)) m r b U B K)
    (il : Γ ⊢[PRAAx] respects p (a+(a+one)) m t c V X L)
    (edge : Γ ⊢[PRAAx] frameEdge p a m b r c t K B C D U L X V G F R z) :
    let k := a+one
    let Q := pw p k
    let H := packedBlock p k Y B F m c b
    let J := packedBlock p k U Z G m r t
    let S := reverseLabel p Q c b r t H R J
    let y := reverseWord Q c b r t H z J
    let M := liftedMove p a m b r B U z
    let N := liftedMove p a m c t X V y
    let G' := crossPlus N F M m
    let F' := crossMinus M G N m
    let H' := packedBlock p k C X F' m b c
    let J' := packedBlock p k V D G' m t r
    Γ ⊢[PRAAx] frameEdge p a m c t b r L X Y Z V K B U G' F' S y ⋏
      reverseLabel p Q b c t r H' S J' ≐ R ⋏ reverseWord Q b c t r H' y J' ≐ z ⋏
      modAt p one G' F m m ⋏ modAt p one F' G m m ⋏
      matEq (matMul (complement N m) G' m m m)
        (matMul F (RationalRadicalConjugacy.shear M m) m m m) m m ⋏
      matEq (matMul F' (RationalRadicalConjugacy.shear N m) m m m)
        (matMul (complement M m) G m m m) m m := by
  intro k Q H J S y M N G' F' H' J'
  dsimp only [frameEdge] at edge
  ipra_obtain ⟨move,g,f,gf,fg,act⟩ := edge
  ipra_obtain ⟨rev,g',f',label,word,gf',fg'⟩ :=
    frameMove_reversal hp u v ik il g f (eqAt hp gf) (eqAt hp fg) (eqAt hp act) move
  unfold plane at u v
  ipra_obtain ⟨_,_,_,_,_,_,_,ub,_⟩ := u
  ipra_obtain ⟨_,_,_,_,_,_,_,vx,_⟩ := v
  ipra_obtain ⟨left,right,back,ret,inv⟩ := shear_arrows (rationalLift Q c t y) ub vx gf fg act
  exact ipra_and [ipra_and [rev,g',f',left,right,back],label,word,gf',fg',ret,inv]

#print axioms frameMove_reversal
#print axioms frameEdge_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
