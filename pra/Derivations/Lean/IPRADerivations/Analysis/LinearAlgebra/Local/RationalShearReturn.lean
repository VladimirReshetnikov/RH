import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMovedBlocks

/-! # Returning along opposite shear lifts

Changing the lift of the negative solution changes the composite
basis by a matrix congruent to the identity. This suffices for
the returned action to have its original reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat matAdd)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (embed shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m b r B U K X Y M N : PTm n}

theorem opposite_bases (hp : Γ ⊢[PRAAx] prime p)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (opp : Γ ⊢[PRAAx] modAt p (a+k) (matAdd (embed B U Y m b r)
      (embed B U X m b r) m m) (zeroMat m m) m m) :
    let M := fractionalMove p a B U X m b r
    let N := fractionalMove p a B U Y m b r
    Γ ⊢[PRAAx] modAt p k (matMul (shear N m) (shear M m) m m m) (identityMat m) m m ⋏
      modAt p k (matMul (complement M m) (complement N m) m m m) (identityMat m) m m := by
  intro M N
  have err := divide_power_bound hp opp
  refine .andI (of_equal hp ?_ err) (symmAt hp (of_equal hp ?_ err))
  · unfold M N fractionalMove shear embed
    ipra_mat_expr [ub]
  · unfold M N fractionalMove complement embed
    ipra_mat_expr [ub]

theorem near_identity_action (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (l : Γ ⊢[PRAAx] modAt p k M (identityMat m) m m)
    (r : Γ ⊢[PRAAx] modAt p k N (identityMat m) m m)
    (wn : Γ ⊢[PRAAx] wellFormedRect N m m) :
    Γ ⊢[PRAAx] modAt p k (matMul (matMul M K m m m) N m m m) K m m := by
  have i := integral_of_bound hp wn (from_difference hp (lowerAt (zero_le _) r)
    (of_integral hp (integralRect_identityMat p m hp)))
  have mk := congrAt hp (rightAt hp l ik) (matEq_refl _ _ _) (matMul_id_left _ _ _)
  exact transAt hp (rightAt hp mk i) (congrAt hp (leftAt hp ik r)
    (matEq_refl _ _ _) (matMul_id_right _ _ _))

theorem opposite_action (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (opp : Γ ⊢[PRAAx] modAt p (a+k) (matAdd (embed B U Y m b r)
      (embed B U X m b r) m m) (zeroMat m m) m m) :
    let M := fractionalMove p a B U X m b r
    let N := fractionalMove p a B U Y m b r
    Γ ⊢[PRAAx] modAt p k (movedAction (movedAction K M m) N m) K m m := by
  have pair := opposite_bases hp ub opp
  have h := near_identity_action hp ik pair.andE₁ pair.andE₂ (wellFormedRect_matMul _ _ _ _ _)
  refine congrAt hp h ?_ (matEq_refl _ _ _)
  unfold movedAction
  ipra_mat_mul

#print axioms opposite_bases
#print axioms near_identity_action
#print axioms opposite_action

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
