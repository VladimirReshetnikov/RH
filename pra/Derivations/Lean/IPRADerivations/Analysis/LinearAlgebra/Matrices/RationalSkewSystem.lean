import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSandwich
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewCorrection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewProduct

/-! # Solve a skew matrix equation over an integral lattice

D and K act on different lattices and intertwine along P. Neither
needs to be invertible. A supplies a solution of the unconstrained
equation on X, and the correction enforces skew symmetry. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left
  transpose_matSub transpose_matAdd matSub_zero_right)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P X A D K B C p r : PTm n}
open RationalIntegralBlocks (integerRect)

theorem solution_skew (A D : PTm n) (h : Γ ⊢[PRAAx] skew (cross P X p r) r) :
    Γ ⊢[PRAAx] skew (solution P X A D p r) p :=
  adjust_skew _ (sandwich A h)

theorem solve_integral (ip : Γ ⊢[PRAAx] integerRect P p r) (ix : Γ ⊢[PRAAx] integerRect X p r)
    (ia : Γ ⊢[PRAAx] integerRect A r p) (id' : Γ ⊢[PRAAx] integerRect D p p)
    (h : Γ ⊢[PRAAx] skew (cross P X p r) r)
    (act : Γ ⊢[PRAAx] matEq (matMul D P p p r) (matMul P K p r r) p r)
    (solve : Γ ⊢[PRAAx] matEq (matMul (matMul X A p r p) P p p r) (matMul X K p r r) p r) :
    let S := solution P X A D p r
    Γ ⊢[PRAAx] integerRect S p p ⋏ skew S p ⋏
      matEq (matMul S P p p r) (matMul (transpose D p p) (matMul X K p r r) p p r) p r :=
  .andI (integral ip ix ia id') (.andI (solution_skew A D h) (solution_mul h act solve))

#print axioms solve_integral

end LeanProofs.IPRA.Analysis.RationalSkew
