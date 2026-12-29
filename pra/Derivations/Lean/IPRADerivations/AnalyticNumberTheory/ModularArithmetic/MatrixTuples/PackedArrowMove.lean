import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameEdge
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalArrowPair
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReadArrows

/-! # Reading a shear move from two finite precision maps

The move test requires integrality in the transported basis.
All further precision and degree conclusions come from the
common evaluation data for the two arrows. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a e m b c r t A P B C D U X Y Z V S T K L R z : PTm n}

def arrowMove (p a m b r K B C D U S T R z : PTm n) :=
  let M := liftedMove p a m b r B U z
  frameMove p a m b r K B C D U R z ⋏
    integralRect p (readForward p a m M S) m m ⋏ integralRect p (readBackward p a m M T) m m

ipra_subst arrowMove [subst_liftedMove,subst_frameMove,subst_integralRect,subst_readForward,subst_readBackward]

theorem arrowMove_data (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (u : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (v : Γ ⊢[PRAAx] plane p e (a+one) P m c t X Y Z V)
    (pair : Γ ⊢[PRAAx] arrowPair p a e (a+one) m A P K L S T)
    (edge : Γ ⊢[PRAAx] arrowMove p a m b r K B C D U S T R z) :
    let k := a+one
    let M := liftedMove p a m b r B U z
    let G := readForward p a m M S
    let F := readBackward p a m M T
    Γ ⊢[PRAAx] respects p (a+k) m r c U X G ⋏ respects p (a+k) m t b V B F ⋏
      modAt p k (matMul G F m m m) (identityMat m) m m ⋏
      modAt p k (matMul F G m m m) (identityMat m) m m ⋏
      modAt p k (matMul (destination p a m b r K B U z) G m m m) (matMul G L m m m) m m := by
  have d := u
  unfold plane at d
  ipra_obtain ⟨_,_,_,_,_,_,_,ub,_⟩ := d
  let Q := pw p (a+one)
  have h := read_arrows a (rationalLift Q b r z) S T hp ub
  exact arrowPair_comparison hp he u v (integral_rationalLift Q b r z hp)
    edge.andE₂.andE₁ edge.andE₂.andE₂ h.andE₁ h.andE₂ pair

theorem arrowMove_degree (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (x : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (y : Γ ⊢[PRAAx] shearFrame p a e P m c L X Y Z V)
    (pair : Γ ⊢[PRAAx] arrowPair p a e (a+one) m A P K L S T)
    (edge : Γ ⊢[PRAAx] arrowMove p a m b (monus m b) K B C D U S T R z) :
    Γ ⊢[PRAAx] frameDegree p a m b (monus m b) K B C D U ≐
      frameDegree p a m c (monus m c) L X Y Z V := by
  dsimp only [shearFrame] at x y
  ipra_obtain ⟨_,_,u,ik,ck,_⟩ := x
  ipra_obtain ⟨_,_,v,il,cl,_⟩ := y
  ipra_obtain ⟨g,f,gf,fg,act⟩ := arrowMove_data hp he u v pair edge
  exact frameComparison_degree p (frameMove_comparison hp u v (.andI ik ck) (.andI il cl)
    g f gf fg act edge.andE₁)

#print axioms arrowMove_data
#print axioms arrowMove_degree

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
