import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail

/-! # Prefixes of the rows of an integral matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLevelPrefix

open_ipra
open RationalBlockMatrices (subMat subst_subMat vcatMat)
open RationalIntegralBlocks (integerRect)
open RationalKernelTail (integer_submatrix)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalOrthogonalBasis (subMat_full)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W k p q : PTm n}

def rows (W k p : PTm n) := subMat W zero zero k p
def nextRow (W k p : PTm n) := subMat W k zero one p

ipra_subst rows [subst_subMat]
ipra_subst nextRow [subst_subMat]

theorem full (W q p : PTm n) : Γ ⊢[PRAAx] matEq (rows W q p) W q p :=
  subMat_full W q p

theorem split (W k p : PTm n) :
    Γ ⊢[PRAAx] matEq (rows W (k+one) p)
      (vcatMat (rows W k p) (nextRow W k p) k one p) (k+one) p :=
  matEq_trans (full W (k+one) p) (matEq_vcat_subMat W k one p)

private theorem width (p : PTm n) : Γ ⊢[PRAAx] le (zero+p) p :=
  le_congr (zero_add p).eqSymm (.eqRefl _) (le_refl p)

theorem integer_rows (iw : Γ ⊢[PRAAx] integerRect W q p) (hk : Γ ⊢[PRAAx] le k q) :
    Γ ⊢[PRAAx] integerRect (rows W k p) k p :=
  integer_submatrix (le_trans (width k) hk) (width p) iw

theorem integer_next (iw : Γ ⊢[PRAAx] integerRect W q p) (ht : Γ ⊢[PRAAx] lt k q) :
    Γ ⊢[PRAAx] integerRect (nextRow W k p) one p :=
  integer_submatrix (le_congr (succ_eq_add_one k) (.eqRefl q) ht) (width p) iw

#print axioms full
#print axioms split
#print axioms integer_rows
#print axioms integer_next

end LeanProofs.IPRA.Analysis.RationalLevelPrefix
