import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct

/-! # Congruence and the unit for cyclic products

Entrywise equality suffices to substitute the initial column.
Preservation of the unit only requires the matrix to fix that column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg regRep_congr_matEq algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d X Y : PTm n}

theorem orbitProduct_congr (E e S j : PTm n) (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d X j) (orbitProduct E e S d Y j) d one := by
  ipra_binduct j using [subst_matEq,subst_orbitProduct]
  · exact matEq_trans (orbitProduct_zero E e S d X) (matEq_symm (orbitProduct_zero E e S d Y))
  · ipra_step [ih] with [eq] using [subst_matEq,subst_orbitProduct]
    ipra_scope j sh _
    exact ipra_chain matEq_trans [
      orbitProduct_succ (sh E) (sh e) (sh S) (sh d) (sh X) j,
      matEq_matMul (regRep_congr_matEq (E := sh E) eq)
        (matMul_congr_right (sh S) (sh d) (sh d) one ih),
      matEq_symm (orbitProduct_succ (sh E) (sh e) (sh S) (sh d) (sh Y) j)]

theorem orbitProduct_unit (j : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (unit : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d e j) e d one := by
  ipra_binduct j using [subst_matEq,subst_orbitProduct]
  · exact orbitProduct_zero E e S d e
  · ipra_step [ih] with [alg,unit] using [subst_matEq,subst_matMul,subst_orbitProduct,subst_isRatAlg]
    ipra_scope j sh _
    have fix := matEq_trans (matMul_congr_right (sh S) (sh d) (sh d) one ih) unit
    exact ipra_chain matEq_trans [
      orbitProduct_succ (sh E) (sh e) (sh S) (sh d) (sh e) j,
      matMul_congr_right (RationalStarAlgebraTraceForm.regRep (sh E) (sh d) (sh e))
        (sh d) (sh d) one fix,
      algCoords_regRep (sh E) (sh e) (sh d) (sh e) alg]

#print axioms orbitProduct_congr
#print axioms orbitProduct_unit

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
