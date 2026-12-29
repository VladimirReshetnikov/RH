import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPatch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualSquareZero
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPatchIntertwining

/-! # Preserving integral operators and forms by a finite test

Approximate commutation for an operator and approximate skew
adjointness for a form are instances of the same intertwining
condition. Testing at depth 2a+k suffices for integrality over
the integers and agreement to depth k. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt congrAt)
open RationalRadicalConjugacy (shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k X A m : PTm n}

theorem patchMove_commuting (t D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (ia : Γ ⊢[PRAAx] integerRect A m m)
    (h : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul X A m m m) (matMul A X m m m) m m) :
    let U := movedAction A (patchMove p a t D X m) m
    Γ ⊢[PRAAx] integerRect U m m ⋏ modAt p k U A m m := by
  have e := patch_intertwining_at t D hp sq h
  have i := integral_product_pair hp (integral_of_integer hp ia) e
  exact .andI (patchMove_action_integer hp ia i.andE₁) e

theorem patchMove_skew (t D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (ia : Γ ⊢[PRAAx] integerRect A m m)
    (h : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul (dualMove X m) A m m m) (matMul A X m m m) m m) :
    let V := complement (patchMove p a t D X m) m
    let U := matMul (matMul (transpose V m m) A m m m) V m m m
    Γ ⊢[PRAAx] integerRect U m m ⋏ modAt p k U A m m := by
  intro V U
  have e : Γ ⊢[PRAAx] modAt p k U A m m := by
    refine congrAt hp (patch_intertwining_at t D hp sq h) ?_ (matEq_refl _ _ _)
    unfold U V patchMove undoPower dualMove complement shear
    ipra_mat_expr
  have i := integral_product_pair hp (integral_of_integer hp ia) e
  exact .andI (patchMove_form_integer hp ia i.andE₁) e

#print axioms patchMove_commuting
#print axioms patchMove_skew

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
