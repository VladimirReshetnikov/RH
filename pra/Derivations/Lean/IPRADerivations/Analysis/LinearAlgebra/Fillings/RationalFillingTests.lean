import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingProduct
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingIntegral

/-! Test the product of two actions in the original dimensions.
Denominators may cancel before any minor is formed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction
  (fillingValid retainedFillingCount)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem integral_product (D C A d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] integralInputs p D (product D C A d) d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] integralRect p (matMul (action D C d) (action D A d) b b b) b b :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (action_product D C A d hd) (action_integral p D _ d hp hd h)

theorem integral_tests (D C A d R r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] integralInputs p D (product D C A d) d)
    (hr : Γ ⊢[PRAAx] integralRect p R r (retainedFillingCount D d)) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] integralRect p (matMul (matMul R (action D C d) r b b) (action D A d) r b b) r b :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ _ _ _ _ _ _) (integralRect_matMul _ _ _ _ _ _ hp hr (integral_product D C A d hp hd h))

#print axioms integral_product
#print axioms integral_tests

end LeanProofs.IPRA.Analysis.RationalFillingAction
