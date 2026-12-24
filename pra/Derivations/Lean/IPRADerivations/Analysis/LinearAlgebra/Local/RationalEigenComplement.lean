import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorRows

/-! # Complements of approximate left eigenvalues -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalInversion (scaleMat scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A L X m s a b : PTm n}

theorem actsLeft_complement (hp : Γ ⊢[PRAAx] prime p) (ab : Γ ⊢[PRAAx] a + b ≐ one)
    (act : Γ ⊢[PRAAx] actsLeft p k A L m s b) :
    Γ ⊢[PRAAx] actsLeft p k (matSub (identityMat m) A m m) L m s a := by
  refine balanceAt hp ?_ (symmAt hp act)
  refine matEq_trans (matEq_symm (matMul_add_right _ _ _ _ _ _))
    (matEq_trans (matMul_congr_right _ _ _ _ (matAdd_sub_cancel _ _ _ _)) ?_)
  exact matEq_trans (matMul_id_right _ _ _) (matEq_symm (matEq_trans (nat_scale_add _ _ _ _ _)
    (matEq_trans (nat_scale_congr _ _ _ ab) (scaleMat_one _ _ _))))

theorem read_normalized (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integralRect p X m s)
    (act : Γ ⊢[PRAAx] actsLeft p k A L m s a)
    (norm : Γ ⊢[PRAAx] modAt p k (matMul L X s m s) (identityMat s) s s) :
    Γ ⊢[PRAAx] modAt p k (matMul L (matMul A X m m s) s m s)
      (scaleMat (natCode a) (identityMat s) s s) s s :=
  transAt hp (read_product hp act hx) (scaleAt a hp norm)

#print axioms actsLeft_complement
#print axioms read_normalized

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
