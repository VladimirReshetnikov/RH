import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPaddedBasis
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDualSolver

/-! # Recovering independent columns from a polynomial coefficient system

A rational decoder may read one independent table separately in each
coefficient slot. The auxiliary unit rows can live in the target of
the decoder, outside the polynomial table whose dual is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open RationalFullRankSolver (fullColumns full_columns_id_right full_of_recovery)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra (identityMat matEq matMul subst_identityMat subst_matEq subst_matMul)
open RationalPaddedBasis (completed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m Q d b k W V X r : PTm n}

def recovers (F m Q d b k W V X : PTm n) :=
  matEq (matKron V (identityMat m) X k m m)
    (matMul W (system F m Q d b k) (X*m) (b*succ d) (k*m)) (X*m) (k*m)

ipra_subst recovers [subst_matEq,subst_matKron,subst_identityMat,subst_matMul,subst_system]

theorem regular_of_recovery (h : Γ ⊢[PRAAx] fullColumns V X k)
    (read : Γ ⊢[PRAAx] recovers F m Q d b k W V X) :
    Γ ⊢[PRAAx] regular F m Q d b k :=
  full_of_recovery (full_columns_id_right m h) read

theorem regular_of_padded_recovery (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] fullColumns V X r)
    (read : Γ ⊢[PRAAx] recovers F m Q d b k W (completed V X r k) (X+k)) :
    Γ ⊢[PRAAx] regular F m Q d b k :=
  regular_of_recovery (RationalPaddedBasis.full hr h) read

#print axioms regular_of_recovery
#print axioms regular_of_padded_recovery

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
