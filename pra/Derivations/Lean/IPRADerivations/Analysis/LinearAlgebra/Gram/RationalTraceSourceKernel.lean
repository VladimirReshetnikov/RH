import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceImages

/-! # A common projection that kills the standard isotropic space

The three unrestricted blocks act on the positive, negative and first
hyperbolic coordinates. Appending a zero block kills the last isotropic
summand and preserves the prescribed image of the negative columns. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (hcatMat subMat subst_subMat)
open RationalBlockPartitions (upper lower)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_hcat_vcat matMul_zero_right
  matMul_zero_left matAdd_congr_matEq matAdd_zero_left matAdd_zero_right matNeg_congr_matEq
  subst_matNeg)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero matMul_subMat_cols matEq_subMat_hcat_left)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalLattice (matEq_subMat_zero matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h r d : PTm n}

def projection (A B C t p h r : PTm n) :=
  hcatMat (hcatMat A B t p h) (hcatMat C (zeroMat t r) t r r) t (p+h) (r+r)

theorem projection_columns (A B C t p h r : PTm n) :
    let P := projection A B C t p h r
    Γ ⊢[PRAAx] matEq (matMul P (inclusions p h r) t (p+h+(r+r)) (r+h))
      (hcatMat (zeroMat t r) B t r h) t (r+h) := by
  let w := r+h
  let Z := zeroMat t w
  have neg := matEq_trans (matMul_hcat_right (Γ := Γ) B (zeroMat h r) (identityMat h) t h r h)
    (matEq_hcatMat (matMul_zero_right _ _ _ _) (matMul_id_right _ _ _))
  have left := matEq_trans (matMul_hcat_vcat (Γ := Γ) A B (zeroMat p w) (lower r h) t p h w)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) neg) (matAdd_zero_left _ _ _))
  have right := matEq_trans (matMul_hcat_vcat (Γ := Γ) C (zeroMat t r) (zeroMat r w) (upper r h) t r r w)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matMul_zero_left _ _ _ _))
      (matAdd_zero_right Z t w))
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq left right) (matAdd_zero_right _ _ _))

theorem projection_kernel (A B C t : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let P := projection A B C t p h r
    Γ ⊢[PRAAx] matEq (matMul P (standardColumns p h r d) t d r) (zeroMat t r) t r := by
  intro P
  unfold standardColumns
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_matNeg,subst_subMat]
  have cols := le_congr (zero_add (Γ := Γ) r).eqSymm (.eqRefl _) (le_add_right r h)
  have eq := matEq_trans (matMul_subMat_cols P (inclusions p h r) t (p+h+(r+r)) zero r (r+h) cols)
    (matEq_trans (matEq_subMat_zero (le_refl t) (le_add_right r h) (projection_columns A B C t p h r))
      (matEq_subMat_hcat_left _ _ _ _ _))
  exact matEq_trans (matMul_neg_right _ _ _ _ _) (matEq_trans (matNeg_congr_matEq eq)
    (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_zero_right (zeroMat t r) t r))))

#print axioms projection_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
