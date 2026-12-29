import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorBasisChange

/-! # Clearing a rational basis change after tensoring

Tensoring with an integral matrix preserves a clearing exponent.
In particular, the exponent for the transition between two bases
also works for its action on every tensor factor of the regular module. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalEntryExpansion

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (leftInverse)
open RationalKroneckerProduct (matKron matKron_scale_left integralRect_matKron)
open RationalMatrixAlgebra
open RationalMatrixScaling (wellFormedRect_scaleMat)
open RationalPrimeSplitting (tensorBasisChange tensorBasisChange_kron)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a X Y m r t d U V : PTm n}

theorem cleared_matKron (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] cleared p a X m r) (hy : Γ ⊢[PRAAx] integralRect p Y t d) :
    Γ ⊢[PRAAx] cleared p a (matKron X Y m r t d) (m*t) (r*d) :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (matKron_scale_left (natCode (pw p a)) X Y m r t d))
    (integralRect_matKron _ _ _ _ _ _ _ hp hx hy)

theorem cleared_kron_identity (h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] cleared p a X m r) :
    Γ ⊢[PRAAx] cleared p a (matKron X (identityMat h) m r h h) (m*h) (r*h) :=
  cleared_matKron hp hx (integralRect_identityMat p h hp)

theorem cleared_tensorBasisChange (h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] cleared p a (matMul U (leftInverse V m m) m m m) m m) :
    Γ ⊢[PRAAx] cleared p a (tensorBasisChange U V m h) (m*h) (m*h) :=
  cleared_eq hp (tensorBasisChange_kron U V m h) (cleared_kron_identity h hp hx)

#print axioms cleared_matKron
#print axioms cleared_kron_identity
#print axioms cleared_tensorBasisChange

end LeanProofs.IPRA.Analysis.RationalEntryExpansion
