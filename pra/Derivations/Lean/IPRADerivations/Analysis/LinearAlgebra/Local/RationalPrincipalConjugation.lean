import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameScalePrecision

/-! # Principal congruences under a change of frame

An operator congruent to the identity at depth at least a+t remains
integral in either frame and agrees with the identity at depth t. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a t k e i A m b r B C D U X : PTm n}

private theorem principal_of_at {Z Y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (wf : Γ ⊢[PRAAx] wellFormedRect Z m m)
    (eq : Γ ⊢[PRAAx] modAt p t Z Y m m) (id : Γ ⊢[PRAAx] matEq Y (identityMat m) m m) :
    Γ ⊢[PRAAx] integralRect p Z m m ⋏ modAt p t Z (identityMat m) m m := by
  have near := transAt hp eq (eqAt hp id)
  exact .andI (integral_of_bound hp wf (from_difference hp (lowerAt (zero_le t) near)
    (of_integral hp (integralRect_identityMat p m hp)))) near

theorem frameScale_push_principal (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (h : Γ ⊢[PRAAx] le (a+t) k) (dx : Γ ⊢[PRAAx] modAt p k X (identityMat m) m m) :
    let Z := fromScaledFrame p a B C D U m b r X
    Γ ⊢[PRAAx] integralRect p Z m m ⋏ modAt p t Z (identityMat m) m m := by
  refine principal_of_at hp (wellFormedRect_matMul _ _ _ _ _) (frameScale_push_at hp x (lowerAt h dx)) ?_
  dsimp only [fromScaledFrame]
  ipra_mat_mul [(frameScale_inverse a hp x).andE₁]

theorem frameScale_pull_principal (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (h : Γ ⊢[PRAAx] le (a+t) k) (dx : Γ ⊢[PRAAx] modAt p k X (identityMat m) m m) :
    let Z := inScaledFrame p a B C D U m b r X
    Γ ⊢[PRAAx] integralRect p Z m m ⋏ modAt p t Z (identityMat m) m m := by
  refine principal_of_at hp (wellFormedRect_matMul _ _ _ _ _) (frameScale_pull_at hp x (lowerAt h dx)) ?_
  dsimp only [inScaledFrame]
  ipra_mat_mul [(frameScale_inverse a hp x).andE₂]

#print axioms frameScale_push_principal
#print axioms frameScale_pull_principal

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
