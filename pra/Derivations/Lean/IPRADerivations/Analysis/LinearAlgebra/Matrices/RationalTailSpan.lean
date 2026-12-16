import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Recovering a map from the final columns of a spanning family -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_hcat_vcat matMul_zero_left
  matAdd_congr_matEq matAdd_zero_left)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_self matMul_sub_left matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- When D kills the first block W, only the rows of the right inverse
corresponding to the second block X contribute to the reconstruction. -/
theorem tail_span_of_zero (D W X L a b p m : PTm n)
    (kill : Γ ⊢[PRAAx] matEq (matMul D W a b p) (zeroMat a p) a p)
    (inv : Γ ⊢[PRAAx] matEq (matMul (hcatMat W X b p m) L b (p+m) b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (matMul D X a b m) (subMat L p zero m b) a m b) D a b := by
  let T := matMul D X a b m
  let A := subMat L zero zero p b
  let B := subMat L p zero m b
  have recover := matEq_trans (matMul_assoc (Γ := Γ) D (hcatMat W X b p m) L a b (p+m) b)
    (matEq_trans (matMul_congr_right D a b b inv) (matMul_id_right D a b))
  have blocks := matEq_trans (matMul_hcat_right D W X a b p m)
    (matEq_hcatMat kill (matEq_refl T a m))
  have split := matEq_trans (matMul_congr_left L a (p+m) b blocks)
    (matEq_trans (matMul_congr_right _ a (p+m) b (matEq_vcat_subMat L p m b))
      (matMul_hcat_vcat (zeroMat a p) T A B a p m b))
  have drop := matEq_trans (matAdd_congr_matEq (matMul_zero_left (Γ := Γ) a p b A)
      (matEq_refl (matMul T B a m b) a b)) (matAdd_zero_left _ a b)
  exact matEq_trans (matEq_symm (matEq_trans split drop)) recover

theorem tail_span (U V W X L a b p m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul U W a b p) (matMul V W a b p) a p)
    (inv : Γ ⊢[PRAAx] matEq (matMul (hcatMat W X b p m) L b (p+m) b) (identityMat b) b b) :
    let D := matSub U V a b
    Γ ⊢[PRAAx] matEq (matMul (matMul D X a b m) (subMat L p zero m b) a m b) D a b :=
  tail_span_of_zero _ W X L a b p m
    (matEq_trans (matMul_sub_left U V W a b p)
      (matEq_trans (matSub_congr_matEq eq (matEq_refl _ a p)) (matSub_self _ a p))) inv

#print axioms tail_span

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
