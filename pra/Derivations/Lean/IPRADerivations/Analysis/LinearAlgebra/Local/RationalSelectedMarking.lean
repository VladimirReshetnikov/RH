import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChangeMarking
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Local comparison of the patched operator and Gram form

At the selected prime the rational patch is an integral change
of the target lattice, congruent to the identity at the requested
precision. Transport integrality and the marking from the target,
even though its basis may have denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k D X A m R V Q : PTm n}

theorem undoPower_inverse (p a : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m) :
    let M := undoPower p a X m
    Γ ⊢[PRAAx] matEq (matMul (complement M m) (shear M m) m m m) (identityMat m) m m := by
  dsimp only [undoPower,complement,shear]
  ipra_mat_expr [sq]

theorem patchMove_action_at (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] neg (dvd p D))
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m)
    (ia : Γ ⊢[PRAAx] integralRect p (movedAction A (undoPower p a X m) m) m m) :
    let T := movedAction A (undoPower p a X m) m
    let U := movedAction A (patchMove p a k D X m) m
    Γ ⊢[PRAAx] integralRect p U m m ⋏ modAt p k U T m m := by
  intro T U
  ipra_obtain ⟨_,_,ig,g,ifx,f⟩ := patchMove_at a hp hk hd ix sq
  have h := marked_product hp ifx ia ig f g
  have inv := undoPower_inverse p a sq
  suffices e : Γ ⊢[PRAAx] matEq U (matMul (matMul
      (matMul (shear (patchMove p a k D X m) m) (complement (undoPower p a X m) m) m m m)
      T m m m) (matMul (shear (undoPower p a X m) m)
        (complement (patchMove p a k D X m) m) m m m) m m m) m m from
    .andI (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) e h.andE₁)
      (congrAt hp h.andE₂ e (matEq_refl _ _ _))
  unfold U T movedAction
  ipra_mat_mul [inv]

theorem marked_change_form (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matEq (matMul R Q m m m) V m m)
    (iq : Γ ⊢[PRAAx] integralRect p Q m m)
    (lq : Γ ⊢[PRAAx] modAt p k Q (identityMat m) m m)
    (ia : Γ ⊢[PRAAx] integralRect p (matMul (matMul (transpose R m m) A m m m) R m m m) m m) :
    let T := matMul (matMul (transpose R m m) A m m m) R m m m
    let U := matMul (matMul (transpose V m m) A m m m) V m m m
    Γ ⊢[PRAAx] integralRect p U m m ⋏ modAt p k U T m m := by
  intro T U
  have f := marked_pullback hp ia iq lq
  have ht := matEq_trans (matEq_symm (transpose_matMul _ _ _ _ _)) (transpose_congr_matEq h)
  have e : Γ ⊢[PRAAx] matEq U (matMul (matMul (transpose Q m m) T m m m) Q m m m) m m := by
    unfold U T
    ipra_mat_mul [ht,h]
  exact .andI (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) e f.andE₁)
    (congrAt hp f.andE₂ e (matEq_refl _ _ _))

theorem patchMove_form_at (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] neg (dvd p D))
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (sq : Γ ⊢[PRAAx] matEq (matMul X X m m m) (zeroMat m m) m m) :
    let R := complement (undoPower p a X m) m
    let V := complement (patchMove p a k D X m) m
    let T := matMul (matMul (transpose R m m) A m m m) R m m m
    let U := matMul (matMul (transpose V m m) A m m m) V m m m
    (Γ ⊢[PRAAx] integralRect p T m m) →
      (Γ ⊢[PRAAx] integralRect p U m m ⋏ modAt p k U T m m) := by
  intro R V T U ia
  ipra_obtain ⟨_,_,ig,g,_,_⟩ := patchMove_at a hp hk hd ix sq
  exact marked_change_form hp (matMul_inverse_pair_left V m (undoPower_inverse p a sq)) ig g ia

#print axioms undoPower_inverse
#print axioms patchMove_action_at
#print axioms marked_change_form
#print axioms patchMove_form_at

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
