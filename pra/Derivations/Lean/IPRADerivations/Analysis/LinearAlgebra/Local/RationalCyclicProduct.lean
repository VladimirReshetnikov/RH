import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Products along a linear action

Iterate the matrix L(X) S on the unit. Each step applies S to
the preceding product and multiplies the result by X. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalIntegralBlocks (integerBasis integerRect integer_mul integer_power integer_regular)
open RationalMatrixAlgebra (matEq matEq_of_eq matEq_symm matEq_trans matMul subst_matMul
  matMul_congr_left matMul_id_left matMul_replace_left matMul_assoc)
open RationalStarAlgebraTraceForm (algMul algCoords subst_algCoords regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d X : PTm n}

def orbitProduct (E e S d X j : PTm n) :=
  algCoords (power (matMul (regRep E d X) S d d d) d j) e d

ipra_subst orbitProduct [subst_algCoords,subst_power,subst_matMul,subst_regRep]

theorem orbitProduct_zero (E e S d X : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d X zero) e d one :=
  matEq_trans (matMul_congr_left e d d one
    (matEq_of_eq (power_zero (matMul (regRep E d X) S d d d) d))) (matMul_id_left e d one)

theorem orbitProduct_succ (E e S d X j : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d X (succ j))
      (algMul E d X (matMul S (orbitProduct E e S d X j) d d one)) d one := by
  let A := matMul (regRep E d X) S d d d
  exact matEq_trans (matEq_symm (matMul_replace_left e one
    (matEq_symm (matEq_of_eq (power_succ A d j)))))
    (matMul_assoc (regRep E d X) S (orbitProduct E e S d X j) d d d one)

theorem orbitProduct_integer (j : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (is' : Γ ⊢[PRAAx] integerRect S d d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] integerRect (orbitProduct E e S d X j) d one :=
  integer_mul (integer_power j (integer_mul (integer_regular base ix) is')) ie

#print axioms subst_orbitProduct
#print axioms orbitProduct_zero
#print axioms orbitProduct_succ
#print axioms orbitProduct_integer

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
