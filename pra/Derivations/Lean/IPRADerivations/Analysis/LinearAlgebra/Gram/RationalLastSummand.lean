import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing

/-! # The final summand of a block metric

Its coordinate inclusion and reader split the identity, and
the induced rows are the reader followed by the final metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (vcatMat hcatMat blockDiagMat subst_vcatMat subst_hcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matMul_zero_right
  matMul_hcat_vcat matEq_hcatMat matAdd_congr_matEq matAdd_zero_left
  transpose_vcatMat transpose_zeroMat transpose_identityMat)
open RationalLocalLattice (matMul_hcat_blockDiag matMul_hcat_right)
open RationalMatrixAlgebra
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inclusion (p h : PTm n) := vcatMat (zeroMat p h) (identityMat h) p h h

def reader (p h : PTm n) := hcatMat (zeroMat h p) (identityMat h) h p h

ipra_subst inclusion [subst_vcatMat,subst_zeroMat,subst_identityMat]
ipra_subst reader [subst_hcatMat,subst_zeroMat,subst_identityMat]

theorem read_last (p h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (reader p h) (inclusion p h) h (p+h) h) (identityMat h) h h := by
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ h p h h) ?_
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_left _ _ _ _) (matMul_id_left _ h h))
    (matAdd_zero_left _ h h)

theorem last_forms (J C p h : PTm n) :
    Γ ⊢[PRAAx] matEq (forms (blockDiagMat J C p h) (inclusion p h) (p+h) h)
      (matMul C (reader p h) h h (p+h)) h (p+h) := by
  have tr := matEq_trans (transpose_vcatMat (Γ := Γ) (zeroMat p h) (identityMat h) p h h)
    (matEq_hcatMat (transpose_zeroMat p h) (transpose_identityMat h))
  refine matEq_trans (matMul_congr_left _ h (p+h) (p+h) tr) ?_
  refine matEq_trans (matMul_hcat_blockDiag _ _ J C h p h) ?_
  refine matEq_trans (matEq_hcatMat (matMul_zero_left _ _ _ _) (matMul_id_left _ h h)) ?_
  exact matEq_symm (matEq_trans (matMul_hcat_right C _ _ h h p h)
    (matEq_hcatMat (matMul_zero_right _ _ _ _) (matMul_id_right _ h h)))

#print axioms read_last
#print axioms last_forms

end LeanProofs.IPRA.Analysis.RationalMetricGraph
