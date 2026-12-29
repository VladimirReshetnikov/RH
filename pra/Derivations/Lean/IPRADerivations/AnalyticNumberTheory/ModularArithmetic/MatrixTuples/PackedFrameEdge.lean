import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReverseBases
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearClosure

/-! # Comparing the source and the chosen target of a shear

An edge supplies a solution and an exact change of coordinates
from the chosen target action to the transported action. Passing
through the transported action identifies the two original
systems of moves, including their degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a m b c r t e A l P B C D U X Y Z V F G K L R z : PTm n}

def frameDegree (p a m b r K B C D U : PTm n) :=
  let k := a+one
  shearDegree p (pw p k) b r (packedBlock p k C B K m b b) (packedBlock p k U D K m r r)

def frameEdge (p a m b r c t K B C D U L X V G F R z : PTm n) :=
  let d := a+(a+one)
  let K' := destination p a m b r K B U z
  frameMove p a m b r K B C D U R z ⋏
    respects p d m r c U X G ⋏ respects p d m t b V B F ⋏
    matEq (matMul G F m m m) (identityMat m) m m ⋏
    matEq (matMul F G m m m) (identityMat m) m m ⋏
    matEq (matMul K' G m m m) (matMul G L m m m) m m

ipra_subst frameDegree [subst_shearDegree,subst_packedBlock,subst_ap2]
ipra_subst frameEdge [subst_frameMove,subst_destination,subst_respects,subst_matEq,subst_matMul,
  subst_identityMat,subst_ap2]

theorem frameMove_comparison (hp : Γ ⊢[PRAAx] prime p)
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
    Γ ⊢[PRAAx] frameComparison (pw p k) b r c t
      (packedBlock p k C B K m b b) (packedBlock p k U D K m r r)
      (packedBlock p k Y X L m c c) (packedBlock p k V Z L m t t)
      (packedBlock p k Y B F m c b) (packedBlock p k U Z G m r t)
      (packedBlock p k C X G m b c) (packedBlock p k V D F m t r) := by
  ipra_obtain ⟨ix,_,top,bot,low⟩ := frameMove_action hp ik.andE₁ u ik.andE₂ move
  have le := le_add_left (Γ := Γ) (a+one) a
  have left : Γ ⊢[PRAAx] respects p (a+(a+one)) m r b U B (destination p a m b r K B U z) :=
    .andI ix (of_equal hp low ik.andE₂)
  have cmp := packedBlock_comparison hp (le_add_left one a) u v (respects_lower le g)
    (respects_lower le f) (respects_lower le left) (respects_lower le il)
    gf fg act
  dsimp only [packedBlock]
  ipra_rw [← top,← bot] using [subst_frameComparison]
  exact cmp

theorem frameEdge_comparison (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (v : Γ ⊢[PRAAx] plane p l (a+one) P m c t X Y Z V)
    (ik : Γ ⊢[PRAAx] respects p (a+(a+one)) m r b U B K)
    (il : Γ ⊢[PRAAx] respects p (a+(a+one)) m t c V X L)
    (edge : Γ ⊢[PRAAx] frameEdge p a m b r c t K B C D U L X V G F R z) :
    let k := a+one
    Γ ⊢[PRAAx] frameComparison (pw p k) b r c t
      (packedBlock p k C B K m b b) (packedBlock p k U D K m r r)
      (packedBlock p k Y X L m c c) (packedBlock p k V Z L m t t)
      (packedBlock p k Y B F m c b) (packedBlock p k U Z G m r t)
      (packedBlock p k C X G m b c) (packedBlock p k V D F m t r) := by
  dsimp only [frameEdge] at edge
  ipra_obtain ⟨move,g,f,gf,fg,act⟩ := edge
  exact frameMove_comparison hp u v ik il g f (eqAt hp gf) (eqAt hp fg) (eqAt hp act) move

theorem frameEdge_degree (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (y : Γ ⊢[PRAAx] shearFrame p a l P m c L X Y Z V)
    (edge : Γ ⊢[PRAAx] frameEdge p a m b (monus m b) c (monus m c) K B C D U L X V G F R z) :
    Γ ⊢[PRAAx] frameDegree p a m b (monus m b) K B C D U ≐
      frameDegree p a m c (monus m c) L X Y Z V := by
  dsimp only [shearFrame] at x y
  ipra_obtain ⟨_,_,u,ik,ck,_⟩ := x
  ipra_obtain ⟨_,_,v,il,cl,_⟩ := y
  exact frameComparison_degree p (frameEdge_comparison hp u v (.andI ik ck) (.andI il cl) edge)

#print axioms frameMove_comparison
#print axioms frameEdge_comparison
#print axioms frameEdge_degree

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
