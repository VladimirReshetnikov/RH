import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Stabilizers of a rectangular array of rows modulo a prime power -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fixesRows (p s J r A m : PTm n) := modAt p s (matMul J A r m m) J r m

ipra_subst fixesRows [subst_modAt,subst_matMul]

variable {p s J r A B m : PTm n}

theorem fixesRows_id (s J r m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] fixesRows p s J r (identityMat m) m :=
  eqAt hp (matMul_id_right J r m)

theorem fixesRows_congr (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] matEq A B m m)
    (f : Γ ⊢[PRAAx] fixesRows p s J r A m) : Γ ⊢[PRAAx] fixesRows p s J r B m :=
  transAt hp (eqAt hp (matMul_congr_right J r m m (matEq_symm eq))) f

theorem fixesRows_mul (hp : Γ ⊢[PRAAx] prime p) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (fa : Γ ⊢[PRAAx] fixesRows p s J r A m) (fb : Γ ⊢[PRAAx] fixesRows p s J r B m) :
    Γ ⊢[PRAAx] fixesRows p s J r (matMul A B m m m) m :=
  transAt hp (eqAt hp (matEq_symm (matMul_assoc J A B r m m m))) (transAt hp (rightAt hp fa ib) fb)

theorem fixesRows_inverse (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m)
    (fb : Γ ⊢[PRAAx] fixesRows p s J r B m) :
    Γ ⊢[PRAAx] fixesRows p s J r A m :=
  transAt hp (symmAt hp (rightAt hp fb ia))
    (eqAt hp (matMul_inverse_pair_right J r (right_of_equal_width (.eqRefl m) ab)))

theorem fixesRows_principal (hp : Γ ⊢[PRAAx] prime p) (ij : Γ ⊢[PRAAx] integralRect p J r m)
    (c : Γ ⊢[PRAAx] modAt p s A (identityMat m) m m) :
    Γ ⊢[PRAAx] fixesRows p s J r A m :=
  principal_right hp ij c

#print axioms subst_fixesRows
#print axioms fixesRows_id
#print axioms fixesRows_congr
#print axioms fixesRows_mul
#print axioms fixesRows_inverse
#print axioms fixesRows_principal

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
