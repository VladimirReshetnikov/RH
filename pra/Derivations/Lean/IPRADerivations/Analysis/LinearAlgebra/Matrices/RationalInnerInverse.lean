import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # An inner inverse for every rational matrix

Select a basis among the original columns, read coordinates in that
basis, and put them back in the selected positions. No rank or
dimension hypothesis is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalIndependentColumns (selectedRank columnSelector reader selected_factorization
  subst_columnSelector subst_reader)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq matSub_self
  subst_matSub)
open RationalBlockTriangular (zeroMat)
open RationalOrthogonalBasis (subst_absorbRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (A m k : PTm n) :=
  let G := identityMat m
  let r := selectedRank G A m k
  matMul (columnSelector G A m k r) (reader G A m k r) k r m

def kernel (A m k : PTm n) :=
  matSub (identityMat k) (matMul (inverse A m k) A k m k) k k

ipra_subst inverse [subst_matMul,subst_columnSelector,subst_reader,selectedRank,subst_absorbRank,
  subst_identityMat]
ipra_subst kernel [subst_matSub,subst_matMul,subst_inverse,subst_identityMat]

theorem inner (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul (inverse A m k) A k m k) m k k) A m k := by
  let G := identityMat m
  let r := selectedRank G A m k
  let J := columnSelector G A m k r
  let L := reader G A m k r
  have h := selected_factorization G A m k (RationalIdentityMetric.sym (Γ := Γ) m)
    (RationalIdentityMetric.pivots m)
  exact matEq_trans (matMul_congr_right A m k k (matMul_assoc J L A k r m k))
    (matEq_trans (matEq_symm (matMul_assoc A J _ m k r k))
      (matEq_trans (matMul_congr_left _ m r k h.andE₁) h.andE₂.andE₁))

theorem kernel_zero (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (kernel A m k) m k k) (zeroMat m k) m k :=
  matEq_trans (matMul_sub_right A (identityMat k) _ m k k)
    (matEq_trans (matSub_congr_matEq (matMul_id_right A m k) (inner A m k))
      (matSub_self A m k))

#print axioms inner
#print axioms kernel_zero

end LeanProofs.IPRA.Analysis.RationalInnerInverse
