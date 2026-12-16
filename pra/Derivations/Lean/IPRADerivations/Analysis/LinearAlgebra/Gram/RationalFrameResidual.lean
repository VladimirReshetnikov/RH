import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows

/-! # Constraint rows for a scaled residual frame

The lower constraint kills the original columns. The upper one
contributes exactly the first block of rows scaled by the border. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (zeroMat matMul_vcat_left matEq_vcatMat matMul_hcat_vcat
  matMul_zero_left matMul_zero_right matAdd_congr_matEq matAdd_zero_right)
open RationalBorderScale (border)
open RationalKernelProduct (scalar_rows)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y d r h : PTm n}

theorem frame_residual (x z : Coordinates n) (N D : PTm n)
    (kill : Γ ⊢[PRAAx] matEq (matMul z.constraint Y r d (r+h)) (zeroMat r (r+h)) r (r+h)) :
    let X := scaleMat (natCode N) Y d (r+h)
    let M := vcatMat (matMul x.constraint Y r d (r+h)) D r h (r+h)
    let Q := vcatMat (border N r) (zeroMat r r) r r r
    Γ ⊢[PRAAx] matEq (matMul (x.system z r r d) X (r+r) d (r+h))
      (matMul (hcatMat Q (zeroMat (r+r) h) (r+r) r h) M (r+r) (r+h) (r+h)) (r+r) (r+h) := by
  intro X M Q
  let U := matMul x.constraint Y r d (r+h)
  have rows (A : PTm n) : Γ ⊢[PRAAx] matEq (matMul A X r d (r+h))
      (matMul (border N r) (matMul A Y r d (r+h)) r r (r+h)) r (r+h) :=
    matEq_trans (scaleMat_mul_left _ A Y r d _) (matEq_symm (scalar_rows N _ _ r))
  have vanish := matEq_trans (rows z.constraint)
    (matEq_trans (matMul_congr_right _ r r (r+h) kill) (matMul_zero_right r r (r+h) _))
  have stack := matEq_trans (matMul_vcat_left (Γ := Γ) _ _ U r r r (r+h))
    (matEq_vcatMat (matEq_symm (rows x.constraint))
      (matEq_trans (matMul_zero_left r r (r+h) U) (matEq_symm vanish)))
  refine matEq_symm (matEq_trans (matMul_hcat_vcat Q _ U D (r+r) r h (r+h)) ?_)
  exact matEq_trans (matAdd_congr_matEq stack (matMul_zero_left (r+r) h (r+h) D))
    (matEq_trans (matAdd_zero_right _ (r+r) (r+h))
      (matEq_symm (matMul_vcat_left x.constraint z.constraint X r r d (r+h))))

#print axioms frame_residual

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
