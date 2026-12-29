import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedArrowEnumeration
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlagMotion

/-! # A common fractional conjugator for a whole family of actions

Fix the frame and the two diagonal blocks at precision a+1.
Every residue label admits a solution chosen at rank zero that
works for every action in the family. The choice is independent
of the upper right block and of the projector matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 25700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress subst_compress)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m b r A K B C D U W T R z : PTm n}

def shearFibre (p a m b r B C D U W T A K : PTm n) :=
  strongPlane p a (a+one) A m b r B C D U ⋏ integralRect p K m m ⋏
    bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+one))) ⋏
    packedBlock p (a+one) C B K m b b ≐ W ⋏ packedBlock p (a+one) U D K m r r ≐ T

def firstWord (p a b r W T R : PTm n) :=
  shearSelect p (pw p (a+one)) b r W T (pw p a) R zero

def fibreMove (p a m b r B U W T R : PTm n) :=
  let z := firstWord p a b r W T R
  fractionalMove p a B U (rationalLift (pw p (a+one)) b r z) m b r

ipra_subst shearFibre [subst_strongPlane,subst_integralRect,subst_bound,subst_compress,subst_packedBlock]
ipra_subst firstWord [subst_shearSelect,subst_ap2]
ipra_subst fibreMove [subst_fractionalMove,subst_rationalLift,subst_firstWord,subst_ap2]

theorem shearFibre.of_commuting (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] strongPlane p a (a+one) A m b r B C D U)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (c : Γ ⊢[PRAAx] modAt p (a+(a+(a+one))) (matMul A K m m m) (matMul K A m m m) m m) :
    Γ ⊢[PRAAx] shearFibre p a m b r B C D U
      (packedBlock p (a+one) C B K m b b) (packedBlock p (a+one) U D K m r r) A K :=
  ipra_and [f,ik,strongPlane.corner hp f ik c,.eqRefl _,.eqRefl _]

theorem shearFibre.move (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K)
    (counts : Γ ⊢[PRAAx] constantShearCounts p (pw p (a+one)) b r W T (pw p a))
    (hr : Γ ⊢[PRAAx] lt R (size p b r)) :
    Γ ⊢[PRAAx] frameMove p a m b r K B C D U R (firstWord p a b r W T R) := by
  ipra_obtain ⟨_,_,_,w,t⟩ := h
  unfold packedBlock at w t
  dsimp only [frameMove]
  ipra_rw [w,t] using [subst_shearMove]
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (a+one)
  exact (shearSelect_spec counts hr (homCount_positive b r W T pos)).andE₁

theorem shearFibre.forward (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K)
    (counts : Γ ⊢[PRAAx] constantShearCounts p (pw p (a+one)) b r W T (pw p a))
    (hr : Γ ⊢[PRAAx] lt R (size p b r)) :
    let M := fibreMove p a m b r B U W T R
    let Y := RationalRadicalConjugacy.embed B U (rationalLift p b r R) m b r
    Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T (movedAction A M m) (movedAction K M m) ⋏
      modAt p one (movedAction K M m) (matMul K (RationalRadicalConjugacy.shear Y m) m m m) m m := by
  have move := shearFibre.move hp h counts hr
  ipra_obtain ⟨f,ik,corner,w,t⟩ := h
  ipra_obtain ⟨ix,e,top,bot,low⟩ := frameMove_action hp ik f.andE₁ corner move
  refine .andI ?_ e
  exact ipra_and [strongPlane.move hp f (integral_rationalLift _ _ _ _ hp),ix,of_equal hp low corner,
    top.eqTrans w,bot.eqTrans t]

#print axioms shearFibre.of_commuting
#print axioms shearFibre.move
#print axioms shearFibre.forward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
