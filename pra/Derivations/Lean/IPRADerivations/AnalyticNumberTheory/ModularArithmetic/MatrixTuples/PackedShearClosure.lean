import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMotion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMatrixSum

/-! # Closing the local shear test under all its moves

The plane, precision and frame stay fixed along an edge. Only K
changes. Equality of the two packed diagonal blocks transfers the
full set of moves and their counts to the destination. -/

set_option autoImplicit false
set_option maxHeartbeats 1410000
set_option maxRecDepth 24100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixValuation (bound subst_bound of_equal)
open RationalRadicalConjugacy (compress subst_compress)
open RationalSlicedFrame (plane subst_plane)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e A m b K B C D U R z : PTm n}

def shearFrame (p a e A m b K B C D U : PTm n) :=
  let k := a+one
  let r := monus m b
  let W := localPack p k b b (compress C B K m b b)
  let T := localPack p k r r (compress U D K m r r)
  le one b ⋏ lt b m ⋏ plane p e k A m b r B C D U ⋏ integralRect p K m m ⋏
    bound p (compress U B K m r b) r b (ZT.ofNat (a+k)) ⋏ constantShearCounts p (pw p k) b r W T (pw p a)

ipra_subst shearFrame [subst_plane,subst_integralRect,subst_bound,subst_compress,subst_localPack,
  subst_constantShearCounts,subst_ap2]

theorem shearFrame_step (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (move : Γ ⊢[PRAAx] frameMove p a m b (monus m b) K B C D U R z) :
    let r := monus m b
    let K' := destination p a m b r K B U z
    let S := sub p b r zero R
    let y := sub (pw p (a+one)) b r zero z
    Γ ⊢[PRAAx] shearFrame p a e A m b K' B C D U ⋏ frameMove p a m b r K' B C D U S y := by
  dsimp only [shearFrame] at h
  ipra_obtain ⟨lo,hi,f,ik,corner,counts⟩ := h
  have rev := (frameMove_reverse hp ik f corner move).andE₁
  ipra_obtain ⟨ix,_,top,bot,low⟩ := frameMove_action hp ik f corner move
  refine .andI ?_ rev
  dsimp only [shearFrame]
  refine .andI lo (.andI hi (.andI f (.andI ix (.andI (of_equal hp low corner) ?_))))
  ipra_rw [top,bot] using [subst_constantShearCounts]
  exact counts

theorem shearFrame_same_moves (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (move : Γ ⊢[PRAAx] frameMove p a m b (monus m b) K B C D U R z) {S y : PTm n}
    (other : Γ ⊢[PRAAx] frameMove p a m b (monus m b) K B C D U S y) :
    let r := monus m b
    let K' := destination p a m b r K B U z
    Γ ⊢[PRAAx] frameMove p a m b r K' B C D U S y := by
  dsimp only [shearFrame] at h
  ipra_obtain ⟨_,_,f,ik,corner,_⟩ := h
  ipra_obtain ⟨_,_,top,bot,_⟩ := frameMove_action hp ik f corner move
  dsimp only [frameMove]
  ipra_rw [top,bot] using [subst_shearMove]
  exact other

#print axioms shearFrame_step
#print axioms shearFrame_same_moves

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
