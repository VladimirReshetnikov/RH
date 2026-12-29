import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeedProjection

/-! # Tests on the kernels of two seed families

A test annihilating a retained ideal is unchanged by the discarded
kernel. Recovering the retained kernels from the two complementary
coefficients shows that both tests annihilate their convolution. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (args total)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (complement selected_projector idempotent subst_idempotent
  idempotent_congr product_idempotent)
open RationalMatrixAlgebra
open RationalMatrixAverages (delta)
open RationalMatrixTraceAndProjectors (matMul_sub_right matSub_congr_matEq matSub_zero_right
  matSub_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S T l m : PTm n}

theorem RationalIndependentColumns.mul_complement_of_zero {P N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul S P l N N) (zeroMat l N) l N) :
    Γ ⊢[PRAAx] matEq (matMul S (complement P N) l N N) S l N :=
  matEq_trans (matMul_sub_right S (identityMat N) P l N N)
    (matEq_trans (matSub_congr_matEq (matMul_id_right S l N) h) (matSub_zero_right S l N))

namespace RationalProjectedEnergy.ProjectionData

open Regular (ideal orbit centralKernel kernel_difference centralKernel_delta central_difference
  central_delta kernel_product kernel_commutes)

variable {q p d f W Y j k : PTm n}

theorem fromSeeds_test (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hS : let N := total q p d f
          Γ ⊢[PRAAx] matEq (matMul S (ideal W N j (args q p d f)) l N N) (zeroMat l N) l N) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds W j N u
    Γ ⊢[PRAAx] matEq (matMul S (centralKernel K.coeff N u K.coeffArg) l N N) S l N :=
  matEq_trans (matMul_congr_right S l _ _ (matEq_symm (D.fromSeeds_model W j d f hq hp)))
    (RationalIndependentColumns.mul_complement_of_zero hS)

theorem fromSeeds_tests (D J : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hS : let N := total q p d f
          Γ ⊢[PRAAx] matEq (matMul S (ideal W N j (args q p d f)) l N N) (zeroMat l N) l N)
    (hT : let N := total q p d f
          Γ ⊢[PRAAx] matEq (matMul T (ideal Y N k (args q p d f)) m N N) (zeroMat m N) m N) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds W j N u
    let L := J.fromSeeds Y k N u
    Γ ⊢[PRAAx] matEq (matMul S (centralKernel K.coeff N u K.coeffArg) l N N) S l N ⋏
      matEq (matMul T (centralKernel L.coeff N u L.coeffArg) m N N) T m N :=
  .andI (D.fromSeeds_test hq hp hS) (J.fromSeeds_test hq hp hT)

theorem fromSeeds_keep (D : ProjectionData n) (W j d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds W j N u
    Γ ⊢[PRAAx] matEq (centralKernel K.keep N u K.coeffArg) (ideal W N j u) N N := by
  intro N u K
  exact matEq_trans (kernel_difference delta K.coeff N u K.coeffArg)
    (matEq_trans (matSub_congr_matEq (centralKernel_delta d f K.coeffArg hq hp)
      (matEq_symm (D.fromSeeds_model W j d f hq hp))) (matSub_sub_cancel _ _ _ _))

theorem fromSeeds_product_tests (D J : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hS : let N := total q p d f
          Γ ⊢[PRAAx] matEq (matMul S (ideal W N j (args q p d f)) l N N) (zeroMat l N) l N)
    (hT : let N := total q p d f
          Γ ⊢[PRAAx] matEq (matMul T (ideal Y N k (args q p d f)) m N N) (zeroMat m N) m N) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds W j N u
    let L := J.fromSeeds Y k N u
    let P := K.regularProduct L N u
    Γ ⊢[PRAAx] matEq (matMul S P l N N) (zeroMat l N) l N ⋏
      matEq (matMul T P m N N) (zeroMat m N) m N := by
  intro N u K L P
  have left := matEq_trans (matMul_congr_right S l N N (D.fromSeeds_keep W j d f hq hp)) hS
  have right := matEq_trans (matMul_congr_right T m N N (J.fromSeeds_keep Y k d f hq hp)) hT
  have prod := matEq_symm (kernel_product K.keep L.keep d f K.coeffArg L.coeffArg hq hp)
  have comm := kernel_commutes L.keep L.coeffArg hq hp
    (central_difference (central_delta d f K.coeffArg hq hp) (D.fromSeeds_central W j d f hq hp))
  exact .andI (matEq_trans (matMul_congr_right S l N N prod)
    (matEq_trans (matMul_replace_left _ N left) (matMul_zero_left _ _ _ _)))
    (matEq_trans (matMul_congr_right T m N N (matEq_trans prod comm))
      (matEq_trans (matMul_replace_left _ N right) (matMul_zero_left _ _ _ _)))

/-- The regular product from seeds is idempotent before making any
estimates on an auxiliary representation. -/
theorem fromSeeds_product_idempotent (D J : ProjectionData n) (W j Y k d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let K := D.fromSeeds W j N u
    let L := J.fromSeeds Y k N u
    Γ ⊢[PRAAx] idempotent (K.regularProduct L N u) (one*N) := by
  intro N u K L
  ipra_rw [one_mul N] using [subst_idempotent]
  have idem (V r : PTm n) : Γ ⊢[PRAAx] idempotent (ideal V N r u) N :=
    (selected_projector (identityMat N) (orbit V N r u) N (r*N*N) (sym (Γ := Γ) N) (pivots N)).andE₁.andE₁
  have comm := kernel_commutes L.keep L.coeffArg hq hp
    (central_difference (central_delta d f K.coeffArg hq hp) (D.fromSeeds_central W j d f hq hp))
  exact idempotent_congr (kernel_product K.keep L.keep d f K.coeffArg L.coeffArg hq hp)
    (product_idempotent
      (idempotent_congr (matEq_symm (D.fromSeeds_keep W j d f hq hp)) (idem W j))
      (idempotent_congr (matEq_symm (J.fromSeeds_keep Y k d f hq hp)) (idem Y k)) comm)

#print axioms RationalIndependentColumns.mul_complement_of_zero
#print axioms fromSeeds_tests
#print axioms fromSeeds_keep
#print axioms fromSeeds_product_tests
#print axioms fromSeeds_product_idempotent

end RationalProjectedEnergy.ProjectionData

end LeanProofs.IPRA.Analysis
