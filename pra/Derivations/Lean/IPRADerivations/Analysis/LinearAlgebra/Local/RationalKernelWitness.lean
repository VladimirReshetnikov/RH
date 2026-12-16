import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSignedBlock

/-! # A single congruence restriction from an integral row reduction

The trailing columns of the reducing matrix give the square block S
and the row R with W S = M R. The corresponding rows of its inverse
retract the stack of S and −R. No division by M is required. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalKernelTail

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matNeg matMul_hcat_vcat matAdd_congr_matEq)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (inversePair integerRect)
open RationalKernelProduct (levelRestriction)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMatrixAlgebra
open RationalMetricPairing (matEq_of_matSub_zero)
open RationalSignedBlock (entry)
open RationalSignedInteger (normalize_one)
open RationalSingleBlock (single_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W M X Y A p : PTm n}

theorem rows_of_kernel (W C B T p q : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul (hcatMat W C q p q) (vcatMat B (matNeg T q p) p q p)
      q (p+q) p) (zeroMat q p) q p) :
    Γ ⊢[PRAAx] matEq (matMul W B q p p) (matMul C T q q p) q p := by
  have split := matEq_trans (matMul_hcat_vcat (Γ := Γ) W C B (matNeg T q p) q p q p)
    (matAdd_congr_matEq (matEq_refl _ q p) (matMul_neg_right C T q q p))
  exact matEq_of_matSub_zero (matEq_trans (matEq_symm split) h)

theorem witness (iw : Γ ⊢[PRAAx] integerRect W one p)
    (h : Γ ⊢[PRAAx] inversePair X Y (p+one))
    (eq : Γ ⊢[PRAAx] matEq (matMul (hcatMat W (entry (ZT.ofNat M)) one p one) X one (p+one) (p+one))
      (hcatMat A (zeroMat one p) one one p) one (p+one)) :
    Γ ⊢[PRAAx] levelRestriction M (S (D X p) p) p one W (R (D X p) p) (U Y p) one := by
  let T := R (D X p) p
  have rows := matEq_symm (split_rows (Γ := Γ) (D X p) p)
  refine .andI (le_refl _) (.andI (integer_S (integer_D h)) (.andI iw (.andI (integer_U h)
    (.andI ?_ (matEq_trans (matMul_congr_right _ p (p+one) p rows) (left_inverse h))))))
  have vanishes := matEq_trans (matMul_congr_right _ one (p+one) p rows) (kernel eq)
  have rel := rows_of_kernel W (entry (ZT.ofNat M)) _ T p one vanishes
  have scalar := single_congr (rationalEq_of_eq (normalize_one (Γ := Γ) (ZT.ofNat M)).eqSymm)
  exact matEq_trans rel (matEq_trans (matMul_congr_left T one one p scalar)
    (matEq_symm (scaleMat_eq_mul_left (natCode M) T one p)))

#print axioms rows_of_kernel
#print axioms witness

end LeanProofs.IPRA.Analysis.RationalKernelTail
