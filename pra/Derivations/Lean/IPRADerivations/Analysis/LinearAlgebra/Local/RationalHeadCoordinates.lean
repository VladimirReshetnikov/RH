import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdaptedBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Coordinates in the kernel block of a square adapted basis

Read the columns first in the original basis and then in the kernel of F W.
This also gives a section on the first block whenever G X is the identity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F W L X G b m k : PTm n}

def readHead (F W L X b m k : PTm n) :=
  matMul (coords (matMul F W b m m) b m) (matMul L X m m k) (choose F W b m m).p m k

ipra_subst readHead [subst_matMul,subst_coords,choose,subst_nullity]

theorem span
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m m m) (identityMat m) m m)
    (fx : Γ ⊢[PRAAx] matEq (matMul F X b m k) (zeroMat b k) b k) :
    let c := choose F W b m m
    Γ ⊢[PRAAx] matEq (matMul c.first (readHead F W L X b m k) m c.p k) X m k := by
  have back := matEq_trans (matEq_symm (matMul_assoc W L X m m m k))
    (matEq_trans (matMul_congr_left X m m k (right_of_equal_width (.eqRefl _) inv))
      (matMul_id_left X m k))
  have ker := matEq_trans (matMul_assoc F W _ b m m k)
    (matEq_trans (matMul_congr_right F b m k back) fx)
  have coord := recover (construct (matMul F W b m m) b m) ker
  exact matEq_trans (matMul_assoc W _ _ m m _ k)
    (matEq_trans (matMul_congr_right W m m k coord) back)

theorem onto
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m m m) (identityMat m) m m)
    (fx : Γ ⊢[PRAAx] matEq (matMul F X b m k) (zeroMat b k) b k)
    (gx : Γ ⊢[PRAAx] matEq (matMul G X k m k) (identityMat k) k k) :
    let c := choose F W b m m
    Γ ⊢[PRAAx] matEq (matMul (matMul G c.first k m c.p) (readHead F W L X b m k) k c.p k)
      (identityMat k) k k :=
  matEq_trans (matMul_assoc G _ _ k m _ k)
    (matEq_trans (matMul_congr_right G k m k (span inv fx)) gx)

#print axioms span
#print axioms onto

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted
