import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOppositeLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMotion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearReturn

/-! # A bounded shear followed by its reverse in the same frame

The inverse label and solution give another permitted move after
transport. Their lifts need only cancel modulo the working modulus.
The resulting action returns to its original residue modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e m b r A B C D U K R z : PTm n}

theorem destination_bases (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p (a+one)) b r)) :
    let P := pw p (a+one)
    let M := fractionalMove p a B U (rationalLift P b r z) m b r
    let N := fractionalMove p a B U (rationalLift P b r (sub P b r zero z)) m b r
    Γ ⊢[PRAAx] modAt p one (matMul (RationalRadicalConjugacy.shear N m)
      (RationalRadicalConjugacy.shear M m) m m m) (identityMat m) m m ⋏
      modAt p one (matMul (complement M m) (complement N m) m m m) (identityMat m) m m :=
  opposite_bases hp ub (embed_rationalLift_opposite hp (le_add_left one a) ib iu hz)

theorem frameMove_return (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (f : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+one))))
    (move : Γ ⊢[PRAAx] frameMove p a m b r K B C D U R z) :
    let P := pw p (a+one)
    let K' := destination p a m b r K B U z
    let S := sub p b r zero R
    let y := sub P b r zero z
    let K'' := destination p a m b r K' B U y
    Γ ⊢[PRAAx] integralRect p K' m m ⋏ frameMove p a m b r K' B C D U S y ⋏
      bound p (compress U B K' m r b) r b (ZT.ofNat (a+(a+one))) ⋏
      integralRect p K'' m m ⋏ modAt p one K'' K m m := by
  have rev := (frameMove_reverse hp ik f corner move).andE₁
  ipra_obtain ⟨ix,_,_,_,low⟩ := frameMove_action hp ik f corner move
  have small := of_equal hp low corner
  have iy := (frameMove_action hp ix f small rev).andE₁
  unfold plane at f
  ipra_obtain ⟨ib,_,_,iu,_,_,_,ub,_⟩ := f
  have opp := embed_rationalLift_opposite hp (le_add_left one a) ib iu move.andE₂.andE₁
  exact .andI ix (.andI rev (.andI small (.andI iy (opposite_action hp ik ub opp))))

#print axioms destination_bases
#print axioms frameMove_return

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
