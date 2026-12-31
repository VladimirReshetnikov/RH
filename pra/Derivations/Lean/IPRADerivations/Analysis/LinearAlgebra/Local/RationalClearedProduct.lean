import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence

/-! # Clearing the outer factors of a locally integral product

If the middle matrix is integral at a prime, only the two outer
matrices contribute denominators. Any multiples of their respective
clearing factors suffice, even when the prime divides those factors. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixDenominator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalInversion (scaleMat integralRect_scaleMat wellFormedRect_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (nat_scale_mul nat_scale_congr)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B k d e m r t s : PTm n}

theorem integral_multiple (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd (clear A m r) d) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) A m r) m r := by
  have eq := nat_scale_congr A m r ((factor_of_dvd hd).eqTrans (mul_comm _ _))
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans eq (matEq_symm (nat_scale_mul _ _ _ _ _))) ?_
  exact integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat _ _ hp)
    (integral_of_integer hp (integer A m r))

theorem integral_sandwich (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] dvd (clear A m r) d) (hb : Γ ⊢[PRAAx] dvd (clear B t s) e)
    (hk : Γ ⊢[PRAAx] integralRect p k r t) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat (natCode (d*e)) (matMul (matMul A k m r t) B m t s) m s) m s := by
  have eq : Γ ⊢[PRAAx] matEq
      (scaleMat (natCode (d*e)) (matMul (matMul A k m r t) B m t s) m s)
      (matMul (matMul (scaleMat (natCode d) A m r) k m r t) (scaleMat (natCode e) B t s) m t s) m s := by
    refine matEq_trans (nat_scale_congr _ _ _ (mul_comm d e)) ?_
    refine matEq_trans (matEq_symm (nat_scale_mul _ _ _ _ _)) ?_
    ipra_mat_expr
  ipra_mat_integral [integral_multiple hp ha,integral_multiple hp hb] using eq

#print axioms integral_multiple
#print axioms integral_sandwich

end LeanProofs.IPRA.Analysis.RationalMatrixDenominator
