import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionProjector

/-! # A scaled projector on the image of an approximate intertwiner

Let AX agree with XB to k digits, and let B satisfy B² = cB.
Then A²X agrees with cAX to k digits. The map X need not be
integral or injective. Testing a column of X requires only an
integral vector in its domain. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18900

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixValuation (modAt congrAt symmAt transAt leftAt rightAt scaleAt)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k c A B m d X : PTm n}

theorem scaledProjector.on_mapAt (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B d d)
    (h : Γ ⊢[PRAAx] scaledProjector (natCode c) B d)
    (g : Γ ⊢[PRAAx] modAt p k (matMul A X m m d) (matMul X B m d d) m d) :
    Γ ⊢[PRAAx] modAt p k (matMul (matMul A A m m m) X m m d)
      (matMul (scaleMat (natCode c) A m m) X m m d) m d := by
  unfold scaledProjector at h
  have first := congrAt hp (leftAt hp ia g) (matMul_assoc A A X m m m d)
    (matEq_symm (matMul_assoc A X B m m d d))
  have last := congrAt hp (symmAt hp (scaleAt c hp g))
    (matEq_trans (matMul_assoc X B B m d d d)
      (matEq_trans (matMul_congr_right X m d d h) (scaleMat_mul_left _ _ _ _ _ _)))
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
  exact transAt hp first (transAt hp (rightAt hp g ib) last)

theorem scaledProjector.on_vectorAt {v w : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B d d)
    (iw : Γ ⊢[PRAAx] integralRect p w d one)
    (h : Γ ⊢[PRAAx] scaledProjector (natCode c) B d)
    (g : Γ ⊢[PRAAx] modAt p k (matMul A X m m d) (matMul X B m d d) m d)
    (u : Γ ⊢[PRAAx] matEq (matMul X w m d one) v m one) :
    Γ ⊢[PRAAx] modAt p k (matMul (matMul A A m m m) v m m one)
      (matMul (scaleMat (natCode c) A m m) v m m one) m one := by
  have l (T : PTm n) := matEq_trans (matMul_congr_right T m m one (matEq_symm u))
    (matEq_symm (matMul_assoc T X w m m d one))
  exact congrAt hp (rightAt hp (scaledProjector.on_mapAt hp ia ib h g) iw) (l _) (matEq_symm (l _))

#print axioms scaledProjector.on_mapAt
#print axioms scaledProjector.on_vectorAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
