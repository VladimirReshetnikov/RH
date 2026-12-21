import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # An integral section of the transpose from a split stack

When Jᵀ R = S the stacked matrix [S; −R] factors as [Jᵀ; −I] R.
Compose its retraction with the first factor and transpose. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDualRetraction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg matMul_vcat_left matNeg_congr_matEq
  matEq_vcatMat transpose_identityMat)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_mul
  integer_neg integer_vcat rectTests integral_of_integer integer_of_rectTests)
open RationalMatrixDistributivity (matMul_neg_left)
open RationalLocalOptimalCarry (integralRect_transpose transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J U S R m q : PTm n}

theorem integer_transpose (h : Γ ⊢[PRAAx] integerRect J m q) :
    Γ ⊢[PRAAx] integerRect (transpose J m q) q m := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [h] using [rectTests,subst_transpose,subst_prime,subst_integralRect,subst_integerRect]
  exact integralRect_transpose _ _ _ _ (integral_of_integer hp h)

def sectionMat (J U m q : PTm n) :=
  transpose (matMul U (vcatMat (transpose J m q) (matNeg (identityMat m) m m) q m m)
    q (q+m) m) q m

ipra_subst sectionMat [subst_transpose,subst_matMul,subst_vcatMat,subst_matNeg,subst_identityMat]

theorem section_spec (ij : Γ ⊢[PRAAx] integerRect J m q) (iu : Γ ⊢[PRAAx] integerRect U q (q+m))
    (inv : Γ ⊢[PRAAx] matEq (matMul U (vcatMat S (matNeg R m q) q m q) q (q+m) q)
      (identityMat q) q q)
    (eq : Γ ⊢[PRAAx] matEq (matMul (transpose J m q) R q m q) S q q) :
    Γ ⊢[PRAAx] integerRect (sectionMat J U m q) m q ⋏
      matEq (matMul (transpose R m q) (sectionMat J U m q) q m q) (identityMat q) q q := by
  refine .andI (integer_transpose (integer_mul iu
    (integer_vcat (integer_transpose ij) (integer_neg (integer_identity m))))) ?_
  let F := vcatMat (transpose J m q) (matNeg (identityMat m) m m) q m m
  have bot := matEq_trans (matMul_neg_left (Γ := Γ) (identityMat m) R m m q)
    (matNeg_congr_matEq (matMul_id_left R m q))
  have stack := matEq_trans (matMul_vcat_left _ _ R q m m q) (matEq_vcatMat eq bot)
  have left := matEq_trans (matMul_assoc U F R q (q+m) m q)
    (matEq_trans (matMul_congr_right U q (q+m) q stack) inv)
  exact matEq_trans (matEq_symm (transpose_matMul _ R q m q))
    (matEq_trans (transpose_congr_matEq left) (transpose_identityMat q))

#print axioms section_spec

end LeanProofs.IPRA.Analysis.RationalDualRetraction
