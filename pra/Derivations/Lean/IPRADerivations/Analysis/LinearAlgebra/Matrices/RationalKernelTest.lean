import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero

/-! # Testing a family of rows against a single matrix in the kernel

For P = I − R⁻R, the columns of P Pᵀ H lie in the kernel of R.
Their pairing with H has trace ‖Pᵀ H‖², so vanishing of this trace
puts every row of Hᵀ in the row space of R. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalLE_congr reflexive)
open RationalBlockTriangular (zeroMat matMul_zero_pair_left transpose_zeroMat)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_zero)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMetricTraceInequalities (hsNormSq hsInner zero_of_hsNormSq)
open RationalRealification (adjoint_id_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R H b m k : PTm n}

def kernelTest (R H b m k : PTm n) :=
  let P := kernel R b m
  matMul P (matMul (transpose P m m) H m m k) m m k

ipra_subst kernelTest [subst_kernel,subst_matMul,subst_transpose]

theorem kernelTest_zero (R H b m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul R (kernelTest R H b m k) b m k) (zeroMat b k) b k :=
  matMul_zero_pair_left (matMul (transpose (kernel R b m) m m) H m m k) k (kernel_zero R b m)

theorem inRows_of_kernelTest_trace
    (z : Γ ⊢[PRAAx] matTrace (matMul (transpose H m k) (kernelTest R H b m k) k m k) k ≐
      scalarZero) :
    Γ ⊢[PRAAx] inRows R (transpose H m k) b m k := by
  let P := kernel R b m
  let V := matMul (transpose P m m) H m m k
  have e : Γ ⊢[PRAAx] matEq (transpose V m k) (matMul (transpose H m k) P k m m) k m :=
    matEq_trans (transpose_matMul (transpose P m m) H m m k)
      (matMul_congr_right _ k m m (transpose_transpose P m m))
  have h : Γ ⊢[PRAAx] hsNormSq (identityMat m) (identityMat k) V m k ≐ scalarZero := by
    unfold hsNormSq hsInner
    refine Prf.eqTrans (matTrace_congr_matEq ?_) z
    exact matEq_trans (matMul_congr_left V k m k (matEq_trans (adjoint_id_metric V m k) e))
      (matMul_assoc (transpose H m k) P V k m m k)
  have v := zero_of_hsNormSq (rationalLE_congr h.eqSymm (.eqRefl _) (reflexive _))
  exact factor_zero (matEq_trans (matEq_symm e)
    (matEq_trans (transpose_congr_matEq v) (transpose_zeroMat m k)))

theorem inRows_of_kernelTest
    (z : Γ ⊢[PRAAx] matEq (matMul (transpose H m k) (kernelTest R H b m k) k m k)
      (zeroMat k k) k k) :
    Γ ⊢[PRAAx] inRows R (transpose H m k) b m k :=
  inRows_of_kernelTest_trace ((matTrace_congr_matEq z).eqTrans (matTrace_zero k))

#print axioms kernelTest_zero
#print axioms inRows_of_kernelTest_trace
#print axioms inRows_of_kernelTest

end LeanProofs.IPRA.Analysis.RationalInnerInverse
