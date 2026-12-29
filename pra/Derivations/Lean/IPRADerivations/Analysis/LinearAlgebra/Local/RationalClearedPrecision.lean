import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedShear

/-! # Precision lost on multiplying by a rational matrix

Each multiplier whose denominator is cleared by p^a costs a digits.
For a product of two cleared arrows one may cancel both factors
without integrality hypotheses on the original arrows. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scalarMat scaleMat_mul_left scaleMat_mul_right)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k h m r C X Y K L : PTm n}

namespace RationalMatrixValuation

theorem leftAt_cleared (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pw p a)) C h m) h m)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) X Y m r) :
    Γ ⊢[PRAAx] modAt p k (matMul C X h m r) (matMul C Y h m r) h r :=
  cancelPowerAt (e := a) hp (congrAt hp (leftAt hp ic eq)
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) (scaleMat_mul_right _ _ _ _ _ _))

theorem rightAt_cleared (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) X Y m r)
    (ic : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pw p a)) C r h) r h) :
    Γ ⊢[PRAAx] modAt p k (matMul X C m r h) (matMul Y C m r h) m h :=
  cancelPowerAt (e := a) hp (congrAt hp (rightAt hp eq ic)
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)) (scaleMat_mul_left _ _ _ _ _ _))

#print axioms leftAt_cleared
#print axioms rightAt_cleared

end RationalMatrixValuation

namespace RationalSlicedFrame

open RationalMatrixValuation

theorem cancel_cleared_product (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul (clearPower p a X m) (clearPower p a Y m) m m m)
      (scalarMat (natCode (pw p a * pw p a)) m) m m) :
    Γ ⊢[PRAAx] modAt p k (matMul X Y m m m) (identityMat m) m m := by
  unfold clearPower at eq
  refine cancelPowerAt (e := a) hp (cancelPowerAt (e := a) hp (congrAt hp eq ?_ ?_))
  · ipra_mat_expr
  · refine matEq_trans ?_ (matEq_symm (nat_scale_mul _ _ _ _ _))
    ipra_mat_expr

theorem cancel_cleared_action (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) (matMul K (clearPower p a X m) m m m)
      (matMul (clearPower p a X m) L m m m) m m) :
    Γ ⊢[PRAAx] modAt p k (matMul K X m m m) (matMul X L m m m) m m :=
  cancelPowerAt (e := a) hp (congrAt hp eq
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)) (scaleMat_mul_right _ _ _ _ _ _))

#print axioms cancel_cleared_product
#print axioms cancel_cleared_action

end RationalSlicedFrame

end LeanProofs.IPRA.Analysis
