import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaleTests

/-! # Transport integer-valued measurements from a spanning family

A map that agrees on the family with an integral linear combination
of the measurements takes integral values on any vector in its span
with integral measurements. Coordinates in the family can be rational. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalActionScale (integral_readout)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B V R X m s r k p L b E : PTm n}

theorem agree_on_span
    (eq : Γ ⊢[PRAAx] matEq (matMul A V m s r) (matMul B V m s r) m r)
    (span : Γ ⊢[PRAAx] matEq (matMul V R s r k) X s k) :
    Γ ⊢[PRAAx] matEq (matMul A X m s k) (matMul B X m s k) m k :=
  matEq_trans (matMul_congr_right A _ _ _ (matEq_symm span))
    (matEq_trans (matEq_symm (matMul_assoc A V R m s r k))
      (matEq_trans (matMul_congr_left R _ _ _ eq)
        (matEq_trans (matMul_assoc B V R m s r k) (matMul_congr_right B _ _ _ span))))

theorem integral_on_span (hp : Γ ⊢[PRAAx] prime p) (ie : Γ ⊢[PRAAx] integralRect p E m b)
    (eq : Γ ⊢[PRAAx] matEq (matMul A V m s r) (matMul E (matMul L V b s r) m b r) m r)
    (span : Γ ⊢[PRAAx] matEq (matMul V R s r k) X s k)
    (ix : Γ ⊢[PRAAx] integralRect p (matMul L X b s k) b k) :
    Γ ⊢[PRAAx] integralRect p (matMul A X m s k) m k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (agree_on_span (matEq_trans eq (matEq_symm (matMul_assoc E L V m b s r))) span)
    (integral_readout hp ie ix)

#print axioms agree_on_span
#print axioms integral_on_span

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
