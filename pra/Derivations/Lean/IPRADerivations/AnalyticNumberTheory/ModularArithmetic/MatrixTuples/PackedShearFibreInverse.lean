import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFibre
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearArrows

/-! # Inverting the common conjugation on a shear family

Use the negative of the chosen rational lift. This gives the exact
inverse, including on the auxiliary projector. The diagonal residues
and the lower left bound hold in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m b r A K B C D U W T R : PTm n}

theorem shearFibre.backward (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K)
    (counts : Γ ⊢[PRAAx] constantShearCounts p (pw p (a+one)) b r W T (pw p a))
    (hr : Γ ⊢[PRAAx] lt R (size p b r)) :
    let M := fibreMove p a m b r B U W T R
    let Y := embed B U (rationalLift p b r R) m b r
    let back := fun X => matMul (matMul (complement M m) X m m m) (RationalRadicalConjugacy.shear M m) m m m
    Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T (back A) (back K) ⋏
      modAt p one (back K) (matMul K (complement Y m) m m m) m m := by
  have move := shearFibre.move hp h counts hr
  ipra_obtain ⟨f,ik,corner,w,t⟩ := h
  have g := f.andE₁
  dsimp only [plane] at g
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,_,ub,part,_⟩ := g
  have left := compress_integral hp ic ib ik
  have right := compress_integral hp iu id ik
  have sol := solves_of_packed_shear (pw p a) R hp (le_add_left one a) left right
    move.andE₂.andE₁ move.andE₂.andE₂
  have inv := inverse_motion hp ik ib ic id iu (integral_rationalLift p b r R hp)
    ub cb ud part corner sol
  dsimp only at inv
  ipra_obtain ⟨ix,e,top,bot,low⟩ := inv
  refine .andI ?_ e
  exact ipra_and [strongPlane.unmove hp f sol.andE₁,ix,of_equal hp low corner,
    (localPack_eq_of_modAt hp (compress_integral hp ic ib ix) left top).eqTrans w,
    (localPack_eq_of_modAt hp (compress_integral hp iu id ix) right bot).eqTrans t]

theorem shearFibre.inverse (R : PTm n)
    (h : Γ ⊢[PRAAx] shearFibre p a m b r B C D U W T A K) :
    let M := fibreMove p a m b r B U W T R
    Γ ⊢[PRAAx] matEq (matMul (complement M m) (RationalRadicalConjugacy.shear M m) m m m) (identityMat m) m m ⋏
      matEq (matMul (RationalRadicalConjugacy.shear M m) (complement M m) m m m) (identityMat m) m m := by
  have f := h.andE₁.andE₁
  dsimp only [plane] at f
  ipra_obtain ⟨_,_,_,_,_,_,_,ub,_⟩ := f
  exact fractionalMove_inverse p a _ ub

#print axioms shearFibre.backward
#print axioms shearFibre.inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
