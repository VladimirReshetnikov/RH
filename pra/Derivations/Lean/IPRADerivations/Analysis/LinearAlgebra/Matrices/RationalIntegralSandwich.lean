import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular

/-! # Integrality under a change of the middle matrix

The outer rational matrices may have denominators at the tested prime.
If the middle matrix vanishes, the entire product is integral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSandwich

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat integralRect_zeroMat matMul_zero_left matMul_zero_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A X Y B r m k s : PTm n}

theorem transport_congr (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] matEq X Y m k)
    (h : Γ ⊢[PRAAx] integralRect p (matMul (matMul A Y r m k) B r k s) r s) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul A X r m k) B r k s) r s :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_left B r k s (matMul_congr_right A r m k eq)) h

theorem transport_zero (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] matEq X (zeroMat m k) m k) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul A X r m k) B r k s) r s :=
  transport_congr hp h (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matMul_congr_left B r k s (matMul_zero_right r m k A))
      (matMul_zero_left r k s B)) (integralRect_zeroMat p r s hp))

#print axioms transport_congr
#print axioms transport_zero

end LeanProofs.IPRA.Analysis.RationalIntegralSandwich
